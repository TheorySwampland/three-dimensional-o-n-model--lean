module

public import UniqueCFT.Analysis.Rigidity.Straighten
import Mathlib.Tactic.Positivity

/-! A simultaneous contraction controls the work on short chords.
Short paths to the zero set give the power estimate for that same work. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter Metric UniqueCFT.Rigidity
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem primitive_of_contraction [ProperSpace E] (h : Relative G f)
    (hc : LocalContraction (fun x => ‖f x‖)) :
    ∃ S ∈ 𝓝 (0:E), ∃ (U : E → ℝ) (C D δ : ℝ),
      Primitive S (fun x => ‖f x‖) (paired G f) U C ∧ 0 ≤ D ∧ 0 < δ ∧ δ ≤ 1 ∧
      (∀ᶠ x in 𝓝 (0:E), |U x| ≤ D * ‖f x‖ ^ (1+δ)) := by
  obtain ⟨K,hK,r,hr,hb⟩ := h.ball
  obtain ⟨S,hS,hsub,⟨q⟩,A,hA,δ,hδ,hp⟩ := hc r hr
  obtain ⟨hw,ht⟩ := hb r le_rfl
  have hω : ∀ x ∈ S, ‖paired G f x‖ ≤ K * ‖f x‖ := fun x hx => hw x (hsub hx)
  have hcir : Circulation S (fun x => ‖f x‖) (paired G f) K := by
    intro ε hε
    obtain ⟨d,hd,he⟩ := ht ε hε
    exact ⟨d,hd,fun x hx y hy z hz => he x (hsub hx) y (hsub hy) z (hsub hz)⟩
  obtain ⟨U,C,hU⟩ := q.primitive hK (fun _ _ => norm_nonneg _) hω hcir
  have hC := hU.nonneg
  refine ⟨S,hS,U,C,(K*A+C*(2*r)*(2*A+1))*A,δ,hU,by positivity,hδ.1,hδ.2,?_⟩
  filter_upwards [hp,hS] with x hx hxS
  rcases (norm_nonneg (f x)).eq_or_lt with hz | hz
  · rw [hU.vanishes x hxS hz.symm, abs_zero]
    positivity
  obtain ⟨p,h₀,h₁,hm,hv⟩ := hx
  exact hU.along hr hsub hK hω hA hz h₀ h₁ hm hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
