module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Product
import Mathlib.Tactic

/-! The forward and backward entropy tests with arbitrary independent fixed
parameters. Subsets of the grid may be selected in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}
variable [Fintype ι]

open Five.Change (Moment)
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

variable [DecidableEq ι] {a : Fin m → Ω → State ι → State ι}

theorem forward_moment (hΔ : 0 < Δ) (ha : ∀ j, Measurable (Function.uncurry (a j)))
    (S : Finset (Fin m)) :
    Moment (μ.prod (law m ι Δ)) (fun z =>
      ∑ j ∈ S, score Δ (a j z.1 (X z.2 j.val)) (z.2 j)) 0 :=
  product_moment μ (Finset.measurable_fun_sum _ (fun j _ =>
    measurable_score ha j j.val (measurable_pi_apply j)))
      (fun z => forward_on hΔ (a := fun j => a j z) (measurable_parameter ha z) S)

theorem backward_moment (hΔ : 0 < Δ) (ha : ∀ j, Measurable (Function.uncurry (a j)))
    (S : Finset (Fin m)) :
    Moment (μ.prod (law m ι Δ)) (fun z =>
      ∑ j ∈ S, score Δ (a j z.1 (X z.2 (j.val+1))) (residual z.2 j)) 0 :=
  product_moment μ (Finset.measurable_fun_sum _ (fun j _ =>
    measurable_score ha j (j.val+1) (continuous_residual j).measurable))
      (fun z => backward_on hΔ (a := fun j => a j z) (measurable_parameter ha z) S)

theorem product_forward (hΔ : 0 < Δ) (ha : ∀ j, Measurable (Function.uncurry (a j))) :
    Moment (μ.prod (law m ι Δ)) (fun z => forward Δ (fun j => a j z.1) z.2) 0 :=
  forward_moment μ hΔ ha univ

theorem product_backward (hΔ : 0 < Δ) (ha : ∀ j, Measurable (Function.uncurry (a j))) :
    Moment (μ.prod (law m ι Δ)) (fun z => backward Δ (fun j => a j z.1) z.2) 0 :=
  backward_moment μ hΔ ha univ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
