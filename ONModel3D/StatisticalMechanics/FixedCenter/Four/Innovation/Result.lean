module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Test
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Cutoff
import Mathlib.Tactic

/-! Two-sided Gaussian integration by parts for one forward or reverse
innovation. The multiplier need only be measurable in the predictable state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

open Finset
variable {ι : Type} [DecidableEq ι] {m : ℕ} {Δ L B : ℝ}

variable {rev : Bool} {j : Fin m} {i : ι} {D F G χ : Sample m ι → ℝ}

variable [Fintype ι] {H : State ι → ℝ}

theorem bound_of_integrable (hΔ : 0 < Δ) (hd : Measurable D) (hd' : ∀ W, 0 ≤ D W)
    (hc : Control rev j i L D F) (hH : Measurable H)
    (hD : Integrable (fun W => |H (X W (node rev j))| * D W) (law m ι Δ))
    (hF : Integrable (fun W => |H (X W (node rev j))| * F W) (law m ι Δ)) :
    Integrable (fun W => H (X W (node rev j)) * D W * innovation rev j W i) (law m ι Δ) ∧
    |∫ W, H (X W (node rev j)) * D W * innovation rev j W i ∂law m ι Δ| ≤
      Δ * (L * (∫ W, |H (X W (node rev j))| * D W ∂law m ι Δ) +
        ∫ W, |H (X W (node rev j))| * F W ∂law m ι Δ) := by
  let f (W : Sample m ι) := H (X W (node rev j))
  have h : ShiftBound (direction rev j i) L D F := hc
  have hf : Measurable f := hH.comp (continuous_X _).measurable
  have he (W) (r : ℝ) : f (W+r • direction rev j i) = f W :=
    congrArg H (X_shift_node rev j i r W)
  have hu := h.signed hΔ hd hd' hf he hD hF
  have hv (W) : pairing (direction rev j i) W = innovation rev j W i :=
    dot_direction rev j i W
  simp only [hv] at hu
  exact hu

theorem bound (hΔ : 0 < Δ) (hd : Measurable D) (hd' : ∀ W, 0 ≤ D W)
    (hD : Integrable D (law m ι Δ)) (hF : Integrable F (law m ι Δ))
    (hc : Control rev j i L D F)
    (hH : Measurable H) (hb : ∀ x, |H x| ≤ B) :
    Integrable (fun W => H (X W (node rev j)) * D W * innovation rev j W i) (law m ι Δ) ∧
    |∫ W, H (X W (node rev j)) * D W * innovation rev j W i ∂law m ι Δ| ≤
      Δ * (L * (∫ W, |H (X W (node rev j))| * D W ∂law m ι Δ) +
        ∫ W, |H (X W (node rev j))| * F W ∂law m ι Δ) := by
  have hm : Measurable (fun W : Sample m ι => |H (X W (node rev j))|) :=
    continuous_abs.measurable.comp (hH.comp (continuous_X _).measurable)
  have hu : ∀ W : Sample m ι, ‖|H (X W (node rev j))|‖ ≤ B := by
    intro W
    rw [Real.norm_eq_abs,abs_abs]
    exact hb _
  exact bound_of_integrable hΔ hd hd' hc hH
    (hD.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hu))
    (hF.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hu))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end
