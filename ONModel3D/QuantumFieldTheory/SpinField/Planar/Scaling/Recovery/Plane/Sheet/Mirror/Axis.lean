module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Axis.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Bound.Conditional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Rectangle.Piece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A physical margin between a rectangular strip and a buffered
piece gives a lattice reflection line with a full site of clearance. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Critical Filter MeasureTheory StatisticalMechanics CenterPlane UniqueCFT.Entropy
open Stiffness.Markov (upper lower)
open Scaling.Equator.Plane (place)
open Hole.Rectangle (Side hole collar buffer mem_rectangle_coord mem_buffer hole_union_collar coord)
open scoped Topology

private def direction (b : Bool) : ℝ := if b then 1 else -1

private theorem strip_line {a : ℕ → Spacing} {K : Set ℂ} (A : Strip a K)
    (t : ℕ → ℝ) (hscale : ∀ n, Real.exp (t n) = (a n).val⁻¹)
    (B : ℕ → Finset Sweep.Site) (i : Fin 2) (b : Bool) (c : ℝ) {e : ℝ} (he : 0 < e)
    (hK : ∀ z ∈ K, direction b * Height.spaceCoordinate i z ≤ c-e)
    (hB : ∀ n x, x ∈ B n → c+e ≤ direction b * ((x i:ℝ) / Real.exp (t n))) :
    ∃ (m : ℕ → ℤ) (D : ℝ), 0 ≤ D ∧ ∀ᶠ n in atTop,
      |(m n : ℝ)| ≤ D*Real.exp (t n) ∧ OnSide i b (m n) (B n) ∧
      Measurable[observed 2 (half (!b) i.succ (m n))] (A.F n) := by
  let q (x : ℤ) : ℤ := if b then x else -x
  let m (n : ℕ) : ℤ := q ⌊c*Real.exp (t n)⌋
  have hq (x : ℤ) : (q x : ℝ) = direction b * (x:ℝ) := by
    cases b <;> simp [q,direction]
  have hdir : |direction b| = 1 := by
    cases b <;> simp [direction]
  have ha : Tendsto (fun n => (a n).val) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (a n).property.le) (fun n => ?_) A.height
    have hn : (1:ℝ) ≤ A.w n := by exact_mod_cast A.steps n
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (a n).property.le
  refine ⟨m,|c|+1,by positivity,?_⟩
  filter_upwards [Height.eventually_slab_halfspace (a := a) (w := A.w) A.width i hdir he hK,
    ha.eventually_lt_const zero_lt_one] with n hstrip hn
  let r := Real.exp (t n)
  have hr : 0 < r := Real.exp_pos _
  have hr₁ : 1 ≤ r := by
    change 1 ≤ Real.exp (t n)
    rw [hscale n]
    exact (one_le_inv₀ (a n).property).mpr hn.le
  have hmul : (a n).val * r = 1 := by
    change (a n).val * Real.exp (t n) = 1
    rw [hscale n,mul_inv_cancel₀ (a n).property.ne']
  have hm₁ : (⌊c*r⌋ : ℝ) ≤ c*r := Int.floor_le _
  have hm₂ : c*r < (⌊c*r⌋ : ℝ)+1 := Int.lt_floor_add_one _
  have hm_abs : |(m n : ℝ)| = |(⌊c*r⌋ : ℝ)| := by
    cases b <;> simp [m,q,r]
  refine ⟨?_,?_,measurable_observed (A.measurable n) ((A.support n).mono ?_)⟩
  · rw [hm_abs,abs_le]
    have hcl := mul_le_mul_of_nonneg_right (neg_le_abs c) hr.le
    have hcu := mul_le_mul_of_nonneg_right (le_abs_self c) hr.le
    constructor <;> linarith only [hm₁,hm₂,hcl,hcu,hr₁,hr.le]
  · intro x hx
    have hp : c < direction b * ((x i : ℝ)/r) := (lt_add_of_pos_right _ he).trans_le (hB n x hx)
    have hp' := mul_lt_mul_of_pos_right hp hr
    rw [mul_assoc,div_mul_cancel₀ _ hr.ne',← hq] at hp'
    have hi : ⌊c*r⌋ < q (x i) := Int.cast_lt.mp (hm₁.trans_lt hp')
    rw [place_coordinate]
    cases b
    · change x i ≤ -⌊c*r⌋-1
      change ⌊c*r⌋ < -x i at hi
      omega
    · change ⌊c*r⌋+1 ≤ x i
      change ⌊c*r⌋ < x i at hi
      omega
  · intro x hx
    have hi : (a n).val * (q (x i.succ) : ℝ) < c := by
      calc
        _ = direction b * location (a n) x i.succ := by
          rw [hq]
          change (a n).val * (direction b * (x i.succ:ℝ)) =
            direction b * ((a n).val * (x i.succ:ℝ))
          ring
        _ < _ := hstrip hx
    have hqr := mul_lt_mul_of_pos_right hi hr
    rw [mul_right_comm (a n).val,hmul,one_mul] at hqr
    have hfloor : q (x i.succ) ≤ ⌊c*r⌋ := Int.le_floor.mpr hqr.le
    cases b
    · change -⌊c*r⌋ ≤ x i.succ
      change -x i.succ ≤ ⌊c*r⌋ at hfloor
      omega
    · exact hfloor

theorem strip_piece {a : ℕ → Spacing} {u v : ℂ} (A : Strip a (Local.rectangle u v))
    (t : ℕ → ℝ) (hscale : ∀ n, Real.exp (t n) = (a n).val⁻¹)
    {δ M w : ℝ} (hδ : 0 < δ) (hw : 0 < w) (j : Side) :
    ∃ (i : Fin 2) (b : Bool) (m : ℕ → ℤ) (D : ℝ), 0 ≤ D ∧ ∀ᶠ n in atTop,
      |(m n : ℝ)| ≤ D*Real.exp (t n) ∧
      OnSide i b (m n) (hole (fun n => Real.exp (t n)) u v δ M w j n ∪
        collar (fun n => Real.exp (t n)) u v δ M w j n) ∧
      Measurable[observed 2 (half (!b) i.succ (m n))] (A.F n) := by
  let r (n : ℕ) := Real.exp (t n)
  let B (n : ℕ) := hole r u v δ M w j n ∪ collar r u v δ M w j n
  have hbuf {n : ℕ} {x : Sweep.Site} (hx : x ∈ B n) (d : Fin 2) :
      coord (Hole.Rectangle.lower u v δ M j) d + 2*w/3 ≤ (x d : ℝ)/r n ∧
      (x d : ℝ)/r n ≤ coord (Hole.Rectangle.upper u v δ M j) d - 2*w/3 := by
    have hr : 0 < r n := Real.exp_pos _
    have hb : x ∈ buffer r u v δ M w j n := by
      rw [← hole_union_collar hr hw.le]
      exact hx
    exact (mem_buffer hr).mp hb d
  have hline : ∃ (i : Fin 2) (b : Bool) (c : ℝ),
      (∀ z ∈ Local.rectangle u v, direction b*Height.spaceCoordinate i z ≤ c-δ/2) ∧
      ∀ n x, x ∈ B n → c+δ/2 ≤ direction b*((x i:ℝ)/r n) := by
    cases j
    · refine ⟨1,true,v.im+δ/2,?_ ,?_⟩
      · intro z hz
        have h : z.im ≤ v.im := (mem_rectangle_coord.mp hz 1).2
        change 1*z.im ≤ v.im+δ/2-δ/2
        linarith only [h]
      · intro n x hx
        have h : v.im+δ+2*w/3 ≤ (x 1:ℝ)/r n := (hbuf hx 1).1
        change v.im+δ/2+δ/2 ≤ 1*((x 1:ℝ)/r n)
        linarith only [h,hw]
    · refine ⟨1,false,-u.im+δ/2,?_ ,?_⟩
      · intro z hz
        have h : u.im ≤ z.im := (mem_rectangle_coord.mp hz 1).1
        change (-1)*z.im ≤ -u.im+δ/2-δ/2
        linarith only [h]
      · intro n x hx
        have h : (x 1:ℝ)/r n ≤ u.im-δ-2*w/3 := (hbuf hx 1).2
        change -u.im+δ/2+δ/2 ≤ (-1)*((x 1:ℝ)/r n)
        linarith only [h,hw]
    · refine ⟨0,false,-u.re+δ/2,?_ ,?_⟩
      · intro z hz
        have h : u.re ≤ z.re := (mem_rectangle_coord.mp hz 0).1
        change (-1)*z.re ≤ -u.re+δ/2-δ/2
        linarith only [h]
      · intro n x hx
        have h : (x 0:ℝ)/r n ≤ u.re-δ-2*w/3 := (hbuf hx 0).2
        change -u.re+δ/2+δ/2 ≤ (-1)*((x 0:ℝ)/r n)
        linarith only [h,hw]
    · refine ⟨0,true,v.re+δ/2,?_ ,?_⟩
      · intro z hz
        have h : z.re ≤ v.re := (mem_rectangle_coord.mp hz 0).2
        change 1*z.re ≤ v.re+δ/2-δ/2
        linarith only [h]
      · intro n x hx
        have h : v.re+δ+2*w/3 ≤ (x 0:ℝ)/r n := (hbuf hx 0).1
        change v.re+δ/2+δ/2 ≤ 1*((x 0:ℝ)/r n)
        linarith only [h,hw]
  obtain ⟨i,b,c,hK,hB⟩ := hline
  obtain ⟨m,D,hD,h⟩ := strip_line A t hscale B i b c (half_pos hδ) hK hB
  exact ⟨i,b,m,D,hD,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
