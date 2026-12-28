module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bound on the actual lattice curl that is uniform in its support
radius, including the two corners of the linear cutoff. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical Finset
open Equator.Trace.Difference (delta)
open Stress.Fixed.Construction.Displacement renaming step → unitStep

variable {n m H M : ℕ} {a : Spacing} {y z : Site} {X : ℝ}
    {x : Fin n → Site} {v : Flow n}

theorem flux_step (m : ℕ) (j : Fin 3) (h : ‖y-z‖ ≤ 1) :
    |Contact.flux m j y - Contact.flux m j z| ≤ 4 := by
  have h₁ := step_product ⟨1,zero_lt_one⟩ m h j
  change |((1 - Contact.cut m y) - (1 - Contact.cut m z)) *
    (1 * (y j : ℝ) - 0)| ≤ 1 * 3 at h₁
  rw [one_mul,sub_zero,one_mul] at h₁
  have h₂ : |(y j:ℝ) - z j| ≤ 1 := by
    simpa only [Int.norm_eq_abs, Pi.sub_apply, Int.cast_sub] using
      (norm_le_pi_norm (y-z) j).trans h
  have h₃ : |Contact.cut m z * ((y j:ℝ) - z j)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (Contact.cut_nonneg ..)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Contact.cut_le ..)).trans h₂
  rw [show Contact.flux m j y - Contact.flux m j z =
    Contact.cut m z * ((y j:ℝ) - z j) -
      ((1 - Contact.cut m y) - (1 - Contact.cut m z)) * (y j:ℝ) by
        unfold Contact.flux; ring]
  exact (abs_sub _ _).trans ((add_le_add h₃ h₁).trans_eq (by norm_num))

theorem potential_bound (a : Spacing) (H : ℕ) (z : Site) (i j k : Fin 3) (y : Site) :
    |delta i (Ward.potential a H z j k) y| ≤ 2 * (a.val * ‖z‖) := by
  have hp : ‖(y + unitStep i - z) - (y - z)‖ ≤ 1 := by
    rw [show y + unitStep i - z - (y - z) = unitStep i by abel]
    exact Contact.axis_norm i
  have hm : ‖(y - z) - (y - unitStep i - z)‖ ≤ 1 := by
    rw [show y - z - (y - unitStep i - z) = unitStep i by abel]
    exact Contact.axis_norm i
  have h : |Contact.flux (H+2) k (y + unitStep i - z) -
      Contact.flux (H+2) k (y - unitStep i - z)| ≤ 8 :=
    (abs_sub_le _ (Contact.flux (H+2) k (y-z)) _).trans
      ((add_le_add (flux_step _ _ hp) (flux_step _ _ hm)).trans_eq (by norm_num))
  have hv := radial_zero a j z
  rw [radial,sub_zero] at hv
  have ha : 0 < a.val := a.property
  rw [delta,Ward.potential,Ward.potential,← mul_sub,abs_mul,abs_div,abs_of_pos
    (by norm_num : 0 < (4:ℝ))]
  exact (mul_le_mul (div_le_div_of_nonneg_right hv (by norm_num)) h
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem local_bound (a : Spacing) (H : ℕ) (z : Site) (j : Fin 3) (y : Site) :
    |Ward.localFlow a H z j y| ≤ 12 * (a.val * ‖z‖) := by
  rw [Ward.localFlow]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ =>
    (abs_sub _ _).trans (add_le_add (potential_bound a H z k j k y)
      (potential_bound a H z k k j y))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem flow_bound (a : Spacing) (H : ℕ) (j : Fin 3) (y : Site)
    (hx : ∀ i, a.val * ‖x i‖ ≤ X) : |Ward.flow a H x j y| ≤ 12*n*X := by
  rw [Ward.flow]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    (local_bound a H (x i) j y).trans
      (mul_le_mul_of_nonneg_left (hx i) (by norm_num))).trans_eq ?_)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem radial_bound (hv : v x = Ward.flow a H x) (hx : ∀ i, a.val * ‖x i‖ ≤ X)
    (i : Fin n) (j : Fin 3) (z : Site) :
    |radial a (v x) j (x i + z)| ≤ a.val * ‖z‖ + (1 + 12*n)*X := by
  have ha : 0 < a.val := a.property
  have h := radial_zero a j (x i + z)
  rw [radial,sub_zero] at h
  rw [radial,hv]
  refine (abs_sub _ _).trans ((add_le_add h (flow_bound a H j _ hx)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left (norm_add_le (x i) z) ha.le,hx i]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
