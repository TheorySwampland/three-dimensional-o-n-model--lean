module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Definition

/-! Continuity and strict positivity of the boundary partition.
The radius variables and the observed spins can vary together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]

omit [Fintype I] in
theorem continuous_splice (S : Finset I) :
    Continuous (fun p : (I → Spin 2) × (I → Spin 2) => splice S p.1 p.2) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ S
  · simp only [splice,ite_eq_left hi]
    exact (continuous_apply _).comp continuous_snd
  simp only [splice,ite_eq_right hi]
  exact (continuous_apply _).comp continuous_fst

omit [Fintype I] [DecidableEq I] in
theorem density_cont (g : Bridge.Graph I E) :
    Continuous (fun p : (I → ℝ) × (I → Spin 2) => density g p.1 p.2) := by
  unfold density Graph.weaken
  fun_prop

omit [Fintype I] [DecidableEq I] in
theorem density_pos (g : Bridge.Graph I E) (q : I → ℝ) (σ : I → Spin 2) :
    0 < density g q σ := Real.exp_pos _

variable (g : Bridge.Graph I E) (S : Finset I)

theorem fixed_cont :
    Continuous (fun p : (I → Spin 2) × (I → ℝ) => fixedVacuum g S p.1 p.2) := by
  apply continuousOn_univ.mp
  refine continuousOn_integral_of_compact_support
    (f := fun (p : (I → Spin 2) × (I → ℝ)) η => density g p.2 (splice S η p.1))
    isCompact_univ ?_ ?_
  · exact ((density_cont g).comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_splice S).comp (continuous_snd.prodMk
        (continuous_fst.comp continuous_fst))))).continuousOn
  exact fun _ z _ hz => (hz (Set.mem_univ z)).elim

theorem fixed_pos (ξ : I → Spin 2) (q : I → ℝ) : 0 < fixedVacuum g S ξ q := by
  have h : Continuous (fun η => density g q (splice S η ξ)) :=
    (density_cont g).comp (continuous_const.prodMk
      ((continuous_splice S).comp (continuous_id.prodMk continuous_const)))
  exact integral_exp_pos (h.integrable_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
