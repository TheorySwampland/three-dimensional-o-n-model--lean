module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

/-! The separated estimate at every order follows from the finite
local predictions and a microscopic one-variable bound. Choose the
larger of the two magnetic components at each fixed label configuration, so only one tree per group is charged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Cumulant Forest Finset MeasureTheory NonGaussian
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost)
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K k n : ℕ} {B η a C H U D : ℝ}
  {x : Label n → LatticeBond} {r : Label n → ℝ} {g : Label n → Label n}
  {s : Finset (Label n)}

private theorem absorb (hs : ∀ i ∈ s, heat i) (hD : 0 < D)
    (t : Finset (Label n) → Cumulant.Tree (Label n)) :
    2 * (∏ A ∈ leftover g s, D^A.card * branch R a x r (t A) A) ≤
      ∏ A ∈ leftover g s, (2*D)^A.card * branch R a x r (t A) A := by
  let i : Label n := .inr 0
  let A := Cumulant.residual g s (g i)
  have hi : i ∈ A := mem_residual.mpr ⟨fun h => Bool.false_ne_true (hs i h),rfl⟩
  have hA : A ∈ leftover g s := mem_leftover.mpr
    ⟨ne_empty_iff_nonempty.mpr ⟨i,hi⟩,g i,rfl⟩
  have hp : 0 < ∑ A ∈ leftover g s, A.card :=
    (card_pos.mpr ⟨i,hi⟩).trans_le (single_le_sum (f := card) (fun _ _ => Nat.zero_le _) hA)
  simp only [mul_pow,mul_assoc,prod_mul_distrib,prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hp.ne') ?_
  exact mul_nonneg (pow_nonneg hD.le _) (prod_nonneg fun _ _ => (branch_pos ..).le)

theorem split (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : ∀ m ≥ k, Cost betaChi (box (4*m)) (box m) (cubeWall (4*m)) C)
    (hR : 0 < R) (ha : 0 ≤ a) (hH : 0 ≤ H) (hU : 0 ≤ U)
    (hl : Local ν T M R K k a H) (hu : Single ν T M R K a U)
    (hk : 0 < k) (hB : 1 ≤ B) (hb : 64 * (k:ℝ) ≤ B) (hη : 0 < η) :
    Split ν T M R K B η a (2 * cost k η a C H U) := by
  intro n x _ r hr g hg s hs flag
  let F := fun j => ∫ σ, ∏ A ∈ leftover g s, group ν T M R K x flag j A σ ∂ν.toMeasure
  obtain ⟨j,hj,hm⟩ := exists_max_image (colors flag) (fun j => |F j|) (colors_nonempty flag)
  obtain ⟨t,ht,h⟩ := factor hν hC hc hR ha hH hU hl hu hk hB hb hη hr hg s flag j
  refine ⟨t,ht,?_⟩
  rw [projection_group hν hR hs]
  change |∑ j ∈ colors flag, F j| ≤ _
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h₁ := sum_le_card_nsmul _ _ _ hm
  rw [nsmul_eq_mul] at h₁
  refine h₁.trans ((mul_le_mul ?_ h (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).trans
    (absorb hs (cost_pos ..) t))
  exact_mod_cast colors_card flag

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
end
