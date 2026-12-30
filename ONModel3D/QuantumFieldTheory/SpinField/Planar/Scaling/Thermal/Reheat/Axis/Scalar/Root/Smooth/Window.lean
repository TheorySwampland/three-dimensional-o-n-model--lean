module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Axis
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Read.Entry
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Magnetic words well behind the insertion have disjoint lattice windows
of fixed physical size. The axial limit controls their magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open Critical Filter StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Critical.Drop (axial)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Stress (position)
open StatisticalMechanics.Stiffness.Geometry (mem_move_box)
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {n : ℕ} {y : Config 2 n}

/-- Outer points below the insertion and separated from one another. -/
def Below (y : Config 2 n) : Prop :=
  (∀ i, y i 0 < -3) ∧ ∀ i j, i ≠ j → 1 < ‖y i - y j‖

theorem Below.injective (h : Below y) : Function.Injective y := fun i j he => by
  by_contra hn
  have ht := h.2 i j hn
  rw [he,sub_self,norm_zero] at ht
  exact not_lt.mpr zero_le_one ht

private theorem radius_eq (s : Spacing) : innerRadius s 1 = distance s (1/8) := by
  unfold innerRadius distance
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,one_mul,one_mul]

theorem row_cost (h : Realization S b a z Q) (hS : IsRawField S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      let d := innerRadius (a k) 1
      1 ≤ d ∧ (8:ℝ) * d * m (b k) ≤ 1 ∧ (z k).val * leg (XY.freeState (b k)) d ≤ B := by
  have hr : (0:ℝ) < 1/8 := by norm_num
  let d := fun k => distance (a k) (1/8)
  have hm : Tendsto (fun k => (8:ℝ) * d k * m (b k)) atTop (𝓝 0) := by
    have ht := ((distance_limit h.fine hr).mul h.mass).const_mul (8:ℝ)
    rw [mul_zero,mul_zero] at ht
    refine ht.congr fun k => ?_
    rw [mul_mul_mul_comm (a k).val,mul_inv_cancel₀ (a k).property.ne',one_mul]
    dsimp only [d]
    ring
  have hl : Tendsto (fun k => (z k).val * leg (XY.freeState (b k)) (d k))
      atTop (𝓝 (Real.sqrt (profile Q (1/8)))) := by
    refine (h.axis_all hS hr).sqrt.congr fun k => ?_
    change Real.sqrt ((z k).val ^ 2 * axial (XY.freeState (b k)) (d k)) = _
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (z k).property.le]
    rfl
  refine ⟨Real.sqrt (profile Q (1/8)) + 1,by positivity,?_⟩
  filter_upwards [(distance_top h.fine hr).eventually_ge_atTop 1,hm.eventually_le_const one_pos,
    hl.eventually_le_const (lt_add_one _)] with k hk hm' hl'
  simp only [radius_eq]
  exact ⟨hk,hm',hl'⟩

private theorem disjoint {x u : Point 2} (ha : Vanishing a) (hu : 1 < ‖x-u‖) :
    ∀ᶠ k in atTop,
      let d := innerRadius (a k) 1
      Disjoint (move (Collision.cell (a k) x) (box d)) (move (Collision.cell (a k) u) (box (d+1))) := by
  have ht (v : Point 2) : Tendsto (fun k => position (a k) (Collision.cell (a k) v)) atTop (𝓝 v) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun k => Collision.rounded_dist (a k) v) ha)
  have hr : (0:ℝ) < 1/8 := by norm_num
  filter_upwards [((ht x).sub (ht u)).norm.eventually_const_le (show 4*(1/8) < ‖x-u‖ by linarith),
    Tendsto.eventually_le_const hr ha] with k h hk
  have hd : (a k).val * innerRadius (a k) 1 ≤ 1/8 := by
    rw [radius_eq,distance]
    have hpos := (a k).property
    refine (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hr.le (inv_nonneg.mpr hpos.le))) hpos.le).trans_eq ?_
    rw [mul_left_comm,mul_inv_cancel₀ hpos.ne',mul_one]
  exact Gaussian.Read.far h hr hd hd hk

theorem Below.windows (hy : Below y) (ha : Vanishing a) :
    ∀ᶠ k in atTop,
      let w := Collision.cell (a k) ∘ y
      let d := innerRadius (a k) 1
      let T := move (Collision.cell (a k) (axisPoint (-1))) (box d)
      (∀ i, ∀ x ∈ move (w i) (box (d+1)), x 0 < 0) ∧
      (∀ i, Disjoint (move (w i) (box d)) (neighborhood T)) ∧
      (∀ i j, i ≠ j → Disjoint (move (w i) (box d)) (move (w j) (box (d+1)))) := by
  have hs (i : Fin n) : 1 < ‖y i - axisPoint (-1)‖ := by
    refine lt_of_lt_of_le ?_ (norm_le_pi_norm _ 0)
    simp only [Pi.sub_apply,axisPoint,Pi.single_eq_same,Real.norm_eq_abs]
    linarith [hy.1 i,neg_le_abs (y i 0 - -1)]
  have hp (i j : Fin n) : ∀ᶠ k in atTop, i ≠ j →
      Disjoint (move (Collision.cell (a k) (y i)) (box (innerRadius (a k) 1)))
        (move (Collision.cell (a k) (y j)) (box (innerRadius (a k) 1+1))) := by
    by_cases he : i = j
    · exact .of_forall fun _ hn => (hn he).elim
    exact (disjoint ha (hy.2 i j he)).mono fun _ h _ => h
  filter_upwards [eventually_all.mpr (fun i => disjoint ha (hs i)),
    eventually_all.mpr (fun i => eventually_all.mpr (hp i)),
    Tendsto.eventually_le_const one_pos ha] with k h₁ h₂ hk
  refine ⟨?_,fun i => (h₁ i).mono_right (Gaussian.Read.neighbor _ _),h₂⟩
  intro i x hx
  let s := a k
  let d := innerRadius s 1
  let w := Collision.cell s (y i)
  have h₃ : s.val * (w 0 : ℝ) ≤ y i 0 := by
    rw [mul_comm]
    exact (le_div_iff₀ s.property).mp (Int.floor_le _)
  have h₄ : s.val * d ≤ 1/8 := by
    have hb := mul_pos (by norm_num : (0:ℝ) < 8) s.property
    have hf : (d:ℝ) ≤ 1 / (8 * s.val) := Nat.floor_le (div_nonneg zero_le_one hb.le)
    nlinarith only [(le_div_iff₀ hb).mp hf]
  have h₅ : x 0 - w 0 ≤ ((d+1:ℕ):ℤ) := (le_abs_self _).trans (mem_move_box.mp hx 0)
  have h₆ : (x 0:ℝ) - (w 0:ℝ) ≤ (d:ℝ) + 1 := by exact_mod_cast h₅
  have h₇ : s.val ≤ 1 := hk
  have h₈ : s.val * (x 0:ℝ) < 0 := by
    nlinarith only [h₃,h₄,h₇,hy.1 i,mul_le_mul_of_nonneg_left h₆ s.property.le]
  exact_mod_cast neg_of_mul_neg_right h₈ s.property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
end
