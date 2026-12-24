module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Matrix
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Chart
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic

/-! The prediction of the current by the exterior of a cube, averaged over
the positions of the cube. For a suitable choice of the three half periods
the retained waves meet the prediction only through its trace,
center/predict.md, equation (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Angle (core inner innerVector mem_inner)
open Fold (alternating period)
open scoped Matrix

section Factor

variable {ι : Type*} [Fintype ι]

open scoped MatrixOrder in
theorem exists_factor {Q : Matrix ι ι ℝ} (h : Q.PosSemidef) : ∃ B : Matrix ι ι ℝ, Q = Bᵀ * B := by
  classical
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  exact ⟨B,by rw [hB,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial]⟩

theorem factor_form (B : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = ∑ r, (∑ e, B r e * v e)^2 := by
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,dotProduct]
  exact Finset.sum_congr rfl fun r _ => (sq _).symm

theorem factor_trace (B : Matrix ι ι ℝ) : (Bᵀ * B).trace = ∑ r, ∑ e, B r e^2 := by
  rw [Matrix.trace,Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ => (sq _).symm

theorem form_add_le {Q : Matrix ι ι ℝ} (h : Q.PosSemidef) (u v : ι → ℝ) :
    (u + v) ⬝ᵥ (Q *ᵥ (u + v)) ≤ 2 * (u ⬝ᵥ (Q *ᵥ u)) + 2 * (v ⬝ᵥ (Q *ᵥ v)) := by
  obtain ⟨B,rfl⟩ := exists_factor h
  rw [factor_form,factor_form,factor_form,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have he : ∑ e, B r e * (u + v) e = ∑ e, B r e * u e + ∑ e, B r e * v e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => by rw [Pi.add_apply]; ring
  rw [he]
  nlinarith [sq_nonneg (∑ e, B r e * u e - ∑ e, B r e * v e)]

end Factor

variable {P m d l k₀ L L' K : ℕ}

/-- The coordinates of a row on the bonds of one part of the table. -/
def slice (v : ↥(inner m d) → ℝ) (r : Bool) (y : Site) : ℝ :=
  open Classical in if h : (y,side1 r) ∈ inner m d then v ⟨(y,side1 r),h⟩ else 0

theorem side1_injective : Function.Injective side1 := by decide

theorem sum_slice (v g : ↥(inner m d) → ℝ) (f : Bool → Site → ℝ)
    (hg : ∀ e : ↥(inner m d), g e = ∑ r, if e.val.2 = side1 r then f r e.val.1 else 0) :
    ∑ e, v e * g e = ∑ r, ∑ y ∈ core m d, slice v r y * f r y := by
  classical
  have h1 (r : Bool) : ∑ e : ↥(inner m d), v e * (if e.val.2 = side1 r then f r e.val.1 else 0) =
      ∑ y ∈ core m d, slice v r y * f r y := by
    let F (e : Site × Fin 3) : ℝ := if h : e ∈ inner m d then
      v ⟨e,h⟩ * (if e.2 = side1 r then f r e.1 else 0) else 0
    have h2 : ∑ e : ↥(inner m d), v e * (if e.val.2 = side1 r then f r e.val.1 else 0) =
        ∑ e ∈ inner m d, F e := by
      rw [← Finset.sum_coe_sort (inner m d) F]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [F]
      rw [dite_eq_left e.property]
    rw [h2,Angle.inner,Finset.sum_product]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Finset.sum_eq_single (side1 r)]
    · have hm : (y,side1 r) ∈ inner m d := mem_inner.mpr hy
      simp only [F,slice,dite_eq_left hm,ite_true]
    · intro k _ hk
      have hm : (y,k) ∈ inner m d := mem_inner.mpr hy
      simp only [F,dite_eq_left hm,ite_eq_right hk,mul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [Finset.sum_congr rfl fun e _ => by rw [hg e,Finset.mul_sum],Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => h1 r

theorem slice_energy (v : ↥(inner m d) → ℝ) :
    ∑ r, ∑ y ∈ core m d, slice v r y^2 ≤ ∑ e, v e^2 := by
  classical
  let F (e : Site × Fin 3) : ℝ := if h : e ∈ inner m d then v ⟨e,h⟩^2 else 0
  have h2 : ∑ e : ↥(inner m d), v e^2 = ∑ y ∈ core m d, ∑ k, F (y,k) := by
    rw [← Finset.sum_product',← Angle.inner,← Finset.sum_coe_sort (inner m d) F]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [F]
    rw [dite_eq_left e.property]
  rw [h2,Finset.sum_comm]
  refine Finset.sum_le_sum fun y hy => ?_
  have h3 (r : Bool) : slice v r y^2 = F (y,side1 r) := by
    have hm : (y,side1 r) ∈ inner m d := mem_inner.mpr hy
    simp only [F,slice,dite_eq_left hm]
  simp only [h3]
  rw [← Finset.sum_image (f := fun k => F (y,k)) side1_injective.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => ?_
  simp only [F]
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

section Table

variable [NeZero L] [NeZero L'] [NeZero K]

/-- The real vector on the inner bonds carried by one kind of waves. -/
def carried (f : Bool → Site → ℂ) (m d : ℕ) (x : Site) (e : ↥(inner m d)) : ℝ :=
  ∑ r, if e.val.2 = side1 r then (f r (x + e.val.1)).re else 0

theorem innerVector_eq (x : Site) : innerVector (alternating L L' K) m d x =
    carried (fun r => kept r L L' K) m d x + carried (fun r => lost r L L' K) m d x := by
  funext e
  rw [Pi.add_apply,carried,carried,← Finset.sum_add_distrib,innerVector]
  have h (r : Bool) : part L L' K (side1 r) (x + e.val.1) =
      (kept r L L' K (x + e.val.1)).re + (lost r L L' K (x + e.val.1)).re := by
    rw [← Complex.add_re,← kept_add_lost,Complex.ofReal_re]
  have h2 (r : Bool) : ((if e.val.2 = side1 r then (kept r L L' K (x + e.val.1)).re else 0) +
      if e.val.2 = side1 r then (lost r L L' K (x + e.val.1)).re else 0) =
        if e.val.2 = side1 r then part L L' K (side1 r) (x + e.val.1) else 0 := by
    rw [h]
    split_ifs
    · rfl
    · exact add_zero 0
  simp only [h2,Fintype.sum_bool]
  change alternating L L' K (x + e.val.1,e.val.2) =
    (if e.val.2 = 1 then alternating L L' K (x + e.val.1,1) else 0) +
      if e.val.2 = 0 then alternating L L' K (x + e.val.1,0) else 0
  obtain h0 | h0 | h0 : e.val.2 = 0 ∨ e.val.2 = 1 ∨ e.val.2 = 2 := by omega
  · simp [h0]
  · simp [h0]
  · simp [h0,Fold.alternating_two]

theorem lost_energy (x : Site) : carried (fun r => lost r L L' K) m d x ⬝ᵥ
    carried (fun r => lost r L L' K) m d x ≤ ∑ r, ∑ y ∈ core m d, ‖lost r L L' K (x + y)‖^2 := by
  let g := carried (fun r => lost r L L' K) m d x
  have h := sum_slice g g (fun r y => (lost r L L' K (x + y)).re) fun e => rfl
  rw [dotProduct,h]
  refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun y hy => ?_
  have hm : (y,side1 r) ∈ inner m d := mem_inner.mpr hy
  have hs : slice g r y = (lost r L L' K (x + y)).re := by
    rw [slice,dite_eq_left hm]
    simp only [g,carried]
    rw [Finset.sum_eq_single r]
    · rw [ite_eq_left rfl]
    · intro r' _ hr
      rw [ite_eq_right fun h => hr (side1_injective h).symm]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [hs,← sq,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

/-- The prediction averaged over all positions for one table. -/
theorem average_prediction_le {Q : Matrix ↥(inner m d) ↥(inner m d) ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {B : Matrix ↥(inner m d) ↥(inner m d) ℝ} (hB : Q = Bᵀ * B)
    (hQ : ∀ v, v ⬝ᵥ (Q *ᵥ v) ≤ β * (v ⬝ᵥ v)) (hP0 : 0 < P) (hP : period L L' K ∣ P)
    (hd : 2 * d ≤ m) (hL : L ≤ 2*l) (hL' : L' ≤ 2*l) (hK : K ≤ 2*k₀) (hLK : 4 * L ≤ K) :
    average P (fun x => innerVector (alternating L L' K) m d x ⬝ᵥ
      (Q *ᵥ innerVector (alternating L L' K) m d x)) ≤
        4 * ∑ q, ∑ r, harvest l k₀ (width m d) (start r m d) (begins r m d) d
          (pull r m d (slice (B q) r)) L L' K + 16 * β * (width m d)^3 * (L / K) := by
  let u (x : Site) := carried (fun r => kept r L L' K) m d x
  let v (x : Site) := carried (fun r => lost r L L' K) m d x
  have hpsd : Q.PosSemidef := by
    rw [hB,← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Matrix.posSemidef_conjTranspose_mul_self B
  have h1 (x : Site) : innerVector (alternating L L' K) m d x ⬝ᵥ
      (Q *ᵥ innerVector (alternating L L' K) m d x) ≤
        4 * ∑ q, ∑ r, ‖∑ y ∈ core m d, (slice (B q) r y : ℂ) * kept r L L' K (x + y)‖^2 +
          2 * β * ∑ r, ∑ y ∈ core m d, ‖lost r L L' K (x + y)‖^2 := by
    rw [innerVector_eq]
    refine (form_add_le hpsd (u x) (v x)).trans ?_
    have h2 := (hQ (v x)).trans (mul_le_mul_of_nonneg_left (lost_energy x) hβ)
    have h3 : u x ⬝ᵥ (Q *ᵥ u x) ≤ 2 * ∑ q, ∑ r,
        ‖∑ y ∈ core m d, (slice (B q) r y : ℂ) * kept r L L' K (x + y)‖^2 := by
      rw [hB,factor_form,Finset.mul_sum]
      refine Finset.sum_le_sum fun q _ => ?_
      have h4 := sum_slice (B q) (u x) (fun r y => (kept r L L' K (x + y)).re) fun e => rfl
      have h5 (r : Bool) : (∑ y ∈ core m d, slice (B q) r y * (kept r L L' K (x + y)).re)^2 ≤
          ‖∑ y ∈ core m d, (slice (B q) r y : ℂ) * kept r L L' K (x + y)‖^2 := by
        have h6 : ∑ y ∈ core m d, slice (B q) r y * (kept r L L' K (x + y)).re =
            (∑ y ∈ core m d, (slice (B q) r y : ℂ) * kept r L L' K (x + y)).re := by
          rw [Complex.re_sum]
          exact Finset.sum_congr rfl fun y _ => (Complex.re_ofReal_mul _ _).symm
        rw [h6,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
      rw [h4]
      simp only [Fintype.sum_bool]
      have h7 := h5 true
      have h8 := h5 false
      nlinarith [sq_nonneg ((∑ y ∈ core m d, slice (B q) true y * (kept true L L' K (x + y)).re) -
        ∑ y ∈ core m d, slice (B q) false y * (kept false L L' K (x + y)).re)]
    linarith only [h2,h3]
  refine (average_mono h1).trans ?_
  rw [average_add,average_mul,average_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_
  · rw [average_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [average_sum]
    exact Finset.sum_le_sum fun r _ => average_kept hP0 hP hd hL hL' hK r (slice (B q) r)
  · have h2 (r : Bool) : average P (fun x => ∑ y ∈ core m d, ‖lost r L L' K (x + y)‖^2) ≤
        (width m d : ℝ)^3 * (4 * L / K) := by
      have hp : Periodic P fun x => ‖lost r L L' K x‖^2 := fun x z => by
        have h3 : lost r L L' K (x + (P : ℤ) • z) = lost r L L' K x := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [plane_add,freqOf_period hP,mul_one]
        change ‖lost r L L' K (x + (P : ℤ) • z)‖^2 = _
        rw [h3]
      rw [average_window hP0 hp,card_core]
      push_cast
      exact mul_le_mul_of_nonneg_left (average_lost hP0 hP hLK r) (by positivity)
    rw [average_sum]
    simp only [Fintype.sum_bool]
    have h3 := mul_le_mul_of_nonneg_left (add_le_add (h2 true) (h2 false))
      (show 0 ≤ 2 * β by positivity)
    refine h3.trans_eq ?_
    ring

end Table

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
