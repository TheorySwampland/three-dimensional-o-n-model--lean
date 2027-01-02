module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Bound

/-! Restrict one analytic input to all admissible directions. The estimates below use a single coefficient rate even when the direction set is infinite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Filter Finset
open Shield.Frontier.Letter.Activation.Record
open Shield.Spectator.Family (Across along_analytic along_zero)
open scoped Classical Topology

variable {V X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : V → X} {d : ℕ}

def along (γ : X → Fin d → ℝ) (δ : V → X) (i : V) (t : ℝ) := γ (t • δ i)

theorem across_bound {f : V → ℝ → E} (hd : ∀ i, ‖δ i‖ ≤ 1) (hf : Across δ f) :
    ∃ C ≥ (1:ℝ), ∀ i j, ‖Arc.coeff 0 (f i) j‖ ≤ C^(1+j) := by
  obtain ⟨C,hC,h⟩ := hf.bound hd
  refine ⟨C,hC,fun i j => ?_⟩
  have ha := hf.analytic i
  rw [Arc.coeff,dite_eq_left ha,add_comm 1]
  exact h i _ ha.choose_spec j

theorem across_vector {v : V → ℝ → Fin d → ℝ} (hd : ∀ i, ‖δ i‖ ≤ 1) (hv : Across δ v) :
    ∃ C ≥ (1:ℝ), ∀ i j, Budget (fun t => v i t j) C C := by
  obtain ⟨K,hK,hb⟩ := across_bound hd hv
  let L := fun i => (ContinuousLinearMap.proj i : (Fin d → ℝ) →L[ℝ] ℝ)
  have hp := zero_le_one.trans hK
  refine ⟨K,hK,fun i j => ⟨((L j).analyticAt _).comp (hv.analytic i),hp,hp,fun k => ?_⟩⟩
  rw [ray_eval (g := fun t => v i t j) (hv.analytic i) (L j) .rfl,← Real.norm_eq_abs]
  have he := hb i k
  rw [add_comm,pow_succ] at he
  exact (norm_le_pi_norm (Arc.coeff 0 (v i) k) j).trans he

variable {γ : X → Fin d → ℝ} (hd : ∀ i, ‖δ i‖ ≤ 1)
    (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
include hd hγ h₀

theorem along_bound {f : (Fin d → ℝ) → E} (hf : AnalyticAt ℝ f 0) :
    ∃ C ≥ (1:ℝ), ∀ i j, ‖Arc.coeff 0 (f ∘ along γ δ i) j‖ ≤ C^(1+j) :=
  across_bound hd (Across.line δ (hf.comp_of_eq hγ h₀))

theorem along_budget {f : (Fin d → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ C ≥ (1:ℝ), ∀ i, Budget (f ∘ along γ δ i) C C := by
  obtain ⟨C,hC,h⟩ := along_bound hd hγ h₀ hf
  have hp := zero_le_one.trans hC
  refine ⟨C,hC,fun i => ⟨along_analytic (hf.comp_of_eq hγ h₀) (δ i),hp,hp,fun n => ?_⟩⟩
  simpa only [Real.norm_eq_abs,add_comm 1,pow_succ] using h i n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
