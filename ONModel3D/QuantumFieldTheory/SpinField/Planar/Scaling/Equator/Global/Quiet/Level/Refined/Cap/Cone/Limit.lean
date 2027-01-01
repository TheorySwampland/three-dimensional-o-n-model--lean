module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Estimate
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometrically accurate filtered observations have an exact preimage under half of the contraction, with a geometric error estimate and a bound uniform in the observation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone

open Filter Set Real
open scoped Topology InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : H →L[ℂ] H} {u v x : H} {a b C d : ℝ} {N : ℕ}
variable [CompleteSpace H]

theorem limit (hA : ∀ y z, ⟪y,A z⟫_ℂ = ⟪A y,z⟫_ℂ)
    (hC : 0 ≤ C) (ha : 1 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ (1/2:ℝ)^2)
    {f : ℕ → H} (hf : ∀ n, ‖f n‖ ≤ C*a^n)
    (he : ∀ n, ‖A (A (f n)) - v‖ ≤ C*b^n) :
    ∃ y : H, A y = v ∧ ∀ n : ℕ, ‖A (f n)-y‖ ≤ 2*C*(1+a)*(1/2:ℝ)^n := by
  have hs := step hA hC ha hb hab hf he
  have hq : (1/2:ℝ) < 1 := by norm_num
  have hr : b < 1 :=
    (le_mul_of_one_le_left hb ha).trans_lt (hab.trans_lt (by norm_num))
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) (C*(1+a)) hq hs)
  have hh : Tendsto (fun n : ℕ => A (A (f n))) atTop (𝓝 v) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hr).const_mul C
    rw [mul_zero] at hz
    exact squeeze_zero (fun n => norm_nonneg _) he hz
  refine ⟨y,tendsto_nhds_unique ((A.continuous.tendsto y).comp hy) hh,fun n => ?_⟩
  rw [← dist_eq_norm]
  exact (dist_le_of_le_geometric_of_tendsto (1/2) (C*(1+a)) hq hs hy n).trans_eq (by ring)

theorem bounded (hA : ∀ y z, ⟪y,A z⟫_ℂ = ⟪A y,z⟫_ℂ) (hc : ∀ x, ‖A x‖ ≤ ‖x‖)
    (hC : 0 ≤ C) (ha : 1 ≤ a) (hb : 0 ≤ b) (hab : a*b ≤ (1/2:ℝ)^2)
    {f : ℕ → H} (hf : ∀ n, ‖f n‖ ≤ C*a^n)
    (he : ∀ n, ‖A (A (f n)) - v‖ ≤ C*b^n) :
    ∃ y : H, A y = v ∧ ‖y‖ ≤ C + 2*C*(1+a) ∧
      ∀ n : ℕ, ‖A (f n)-y‖ ≤ 2*C*(1+a)*(1/2:ℝ)^n := by
  obtain ⟨y,hy,h⟩ := limit hA hC ha hb hab hf he
  refine ⟨y,hy,?_,h⟩
  have hx := (hc (f 0)).trans (hf 0)
  have hh := h 0
  rw [pow_zero,mul_one] at hx hh
  have hi := norm_le_norm_sub_add y (A (f 0))
  rw [norm_sub_rev] at hi
  exact hi.trans ((add_le_add hh hx).trans_eq (add_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Cone
end
