module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Multi.Law
import Mathlib.Tactic.Linarith

/-! Solve the enlarged recursion and keep every probe
with the given price positive at the same parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology


open ContinuousLinearMap (fst snd inl)
variable {E U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {C b D γ : ℝ} {M : ℕ}

namespace Multi

variable {start : ℝ → U → E × V} {advance : ℝ → E × V → E × V}
    {J : U →L[ℝ] E} {S : E →L[ℝ] E} {h : Data E U}

variable [CompleteSpace E] [CompleteSpace U] [CompleteSpace V]

theorem Law.path (a : Law J S b γ start advance) (hh : h.Bounds C b D γ)
    (hC : 1 ≤ C) (hp : Budget M (C+1) b D γ) (hj : h.J = J) (hs : ∀ i, h.A i = S) :
    ∃ K > (0:ℝ), ∀ R : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), ∃ (v : U) (B : ℕ → E × V),
      ‖v‖ ≤ K*‖t‖ ∧ (∀ j, ‖B j‖ ≤ K*‖t‖*rate b D γ^j) ∧
      B 0 = start t v ∧ (∀ j, B (j+1) = advance t (B j)) ∧
      ∀ ℓ : U →L[ℝ] ℝ, ‖ℓ‖ ≤ R → 1/2 ≤ 1 + ℓ v := by
  obtain ⟨T,L,ht⟩ := a.input hh hC hp.pos hj hs
  obtain ⟨K,hK,hh⟩ := solve hp ht
  refine ⟨K,hK,fun R => ?_⟩
  have hu : Tendsto (fun t : ℝ => R*(K*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℝ)).const_mul K).const_mul R
  filter_upwards [hh,hu.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with t he hu
  obtain ⟨v,B,hv,hB,h₁,h₂⟩ := he
  refine ⟨v,B,hv,hB,h₁,h₂,fun ℓ hℓ => ?_⟩
  have hb := (ℓ.le_opNorm v).trans
    ((mul_le_mul hℓ hv (norm_nonneg _) ((norm_nonneg _).trans hℓ)).trans hu)
  rw [Real.norm_eq_abs] at hb
  linarith only [(abs_le.mp hb).1]

end Multi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
