module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Limit

/-! Translation covariance of the sign kernel. Moving the update
region moves the sign labels along with the interior spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

def moveSigns (a : Site) (Λ : Finset Site) : Assignment Λ ≃ Assignment (move a Λ) :=
  (moveIndex a Λ).arrowCongr (Equiv.refl Bool)

theorem signs_shift (u : Spin N) (a : Site) (σ : SpinConfiguration N) (b : Assignment Λ) :
    signs u (fun i => σ i.val) (moveSigns a Λ b) =
      movePattern N a Λ (signs u (fun i => shift a σ i.val) b) := by
  funext j
  obtain ⟨i,rfl⟩ := (moveIndex a Λ).surjective j
  rw [movePattern_apply]
  simp only [signs,moveSigns,Equiv.arrowCongr_apply,Function.comp_apply,
    Equiv.symm_apply_apply,Equiv.refl_apply]
  rfl

theorem assign_shift (u : Spin N) (a : Site) (σ : SpinConfiguration N) (b : Assignment Λ) :
    shift a (assign u σ (moveSigns a Λ b)) = assign u (shift a σ) b := by
  rw [assign,signs_shift,shift_fill]
  rfl

theorem factor_shift (u : Spin N) (β : ℝ) (a : Site) (σ : SpinConfiguration N)
    (b : Assignment Λ) :
    factor u β σ (moveSigns a Λ b) = factor u β (shift a σ) b := by
  rw [factor,W,signs_shift,weight_move]
  rfl

theorem update_shift (u : Spin N) (β : ℝ) (a : Site) (Λ : Finset Site)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    update u β (move a Λ) (F ∘ shift a) σ = update u β Λ F (shift a σ) := by
  rw [update_quotient,update_quotient,mass,mass,← Equiv.sum_comp (moveSigns a Λ),
    ← Equiv.sum_comp (moveSigns a Λ) (factor u β σ)]
  simp only [Function.comp_apply,assign_shift,factor_shift]

theorem plusLaw_shift (u : Spin N) (β : ℝ) (a : Site) (Λ : Finset Site)
    (σ : SpinConfiguration N) :
    translate a (plusLaw u β (move a Λ) σ) = plusLaw u β Λ (shift a σ) := by
  apply ext_of_observe
  intro S F
  rw [integral_translate _ _ (observe F).continuous,
    integral_plusLaw (F := fun τ => observe F (shift a τ)) _ _ _ _
    ((observe F).continuous.comp (continuous_shift a)),integral_plusLaw _ _ _ _ (observe F).continuous]
  exact update_shift u β a Λ (observe F) (positive u σ)

theorem tendsto_move (a : Site) : Tendsto (move a) atTop atTop := by
  refine tendsto_atTop.mpr fun S => ?_
  filter_upwards [eventually_ge_atTop (move (-a) S)] with Λ h
  intro x hx
  have hm : -a+x ∈ Λ := h ((mem_move _ _).mpr hx)
  simpa only [add_neg_cancel_left] using (mem_move a _).mpr hm

theorem limitLaw_shift (u : Spin N) (hβ : 0 ≤ β) (a : Site) (σ : SpinConfiguration N) :
    translate a (limitLaw u β σ) = limitLaw u β (shift a σ) := by
  refine tendsto_nhds_unique_of_eventuallyEq (((continuous_translate a).tendsto _).comp
    ((tendsto_plusLaw u hβ σ).comp (tendsto_move a))) (tendsto_plusLaw u hβ (shift a σ)) ?_
  exact Eventually.of_forall fun Λ => plusLaw_shift u β a Λ σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
