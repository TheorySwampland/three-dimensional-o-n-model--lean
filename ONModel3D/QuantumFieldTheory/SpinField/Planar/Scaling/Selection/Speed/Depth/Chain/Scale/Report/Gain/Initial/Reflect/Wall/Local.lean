module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall

/-! Local nonnegative readings on a translated free cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open MeasureTheory StatisticalMechanics
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Selection.Network.Eliminate.Wall (Test)

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)
local notation "free" => Recovery.Block.Compact.Cut.law

variable {ν : ProbabilityMeasure Ω} {x y : Site} {r s t : ℕ} {F G : Observable} {K D : ℝ}

/-- A nonnegative local function of the true angles. -/
structure Local (x : Site) (r : ℕ) (F : Observable) : Prop where
  bounded : IsBoundedObservable F
  nonneg : ∀ σ, 0 ≤ F σ
  support : DependsOn F (StatisticalMechanics.move x (box r) : Set Site)

/-- The free charge at a wall, in the original coordinates. -/
def cost (x : Site) (r : ℕ) (F : Observable) : ℝ :=
  ∫ σ, F σ ∂(free (StatisticalMechanics.move x (box (4*r)))).toMeasure

theorem Local.cost_nonneg (h : Local x r F) : 0 ≤ cost x r F := integral_nonneg h.nonneg

theorem Local.cost_le (h : Local x r F) (hG : IsBoundedObservable G) (hle : ∀ σ, F σ ≤ G σ) :
    cost x r F ≤ cost x r G := integral_mono (h.bounded.integrable _) (hG.integrable _) hle

theorem Local.upper (h : Local x r F) : ∃ B, ∀ σ, F σ ≤ B := by
  obtain ⟨B,hB⟩ := h.bounded.2
  exact ⟨B,fun σ => (le_abs_self _).trans (hB σ)⟩

theorem Local.extend (h : Local x r F) (hrs : r ≤ s) : Local x s F :=
  ⟨h.bounded,h.nonneg,h.support.mono
    (Finset.coe_subset.mpr (Finset.map_subset_map.mpr (Cut.box_subset hrs)))⟩

theorem Local.test (h : Local x r F) : F ∘ θ (-x) ∈ Selection.Network.Eliminate.Wall.window r := by
  refine ⟨h.bounded.translate _,fun σ τ hστ => ?_⟩
  apply h.support
  intro z hz
  exact hστ (-x + z) ((mem_move x (-x + z)).mp (by simpa using hz))

theorem unshift (x : Site) (F : Observable) : F ∘ θ (-x) ∘ θ x = F := by
  funext σ
  change F (θ (-x) (θ x σ)) = F σ
  congr 1
  funext i
  simp [StatisticalMechanics.shift,← add_assoc]

theorem mean_shift (hν : IsFreeBoundaryState betaChi ν) (hF : IsBoundedObservable F) (x : Site) :
    (∫ σ, F (θ x σ) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  have ht : MeasurePreserving (θ x) ν.toMeasure ν.toMeasure :=
    (Threshold.state_of_free hν).stationary x
  have he := integral_map ht.measurable.aemeasurable
    (hF.1.aestronglyMeasurable (μ := ν.toMeasure.map (θ x)))
  rwa [ht.map_eq, eq_comm] at he

theorem cost_shift (hF : IsBoundedObservable F) (x : Site) (r : ℕ) :
    cost x r (F ∘ θ x) = ∫ σ, F σ ∂(freeCube r).toMeasure :=
  WallGate.shifted_integral hF.1 x (box (4*r))

theorem positive_prediction (hr : 0 < r) (hF : IsBoundedObservable F) (hp : ∀ σ, 0 ≤ F σ) :
    prediction F r = ∫ σ, F σ ∂(freeCube r).toMeasure := by
  rw [prediction_eq_integral hF.1]
  refine (integral_congr_ae (.of_forall fun _ =>
    abs_of_nonneg (integral_nonneg hp))).trans ?_
  exact wall_integral hr (hF.integrable _)

theorem Local.prediction_eq (h : Local x r F) (hr : 0 < r) :
    prediction (F ∘ θ (-x)) r = cost x r F := by
  have hb : IsBoundedObservable (F ∘ θ (-x)) := h.bounded.translate _
  rw [positive_prediction hr hb (fun σ => h.nonneg _),← cost_shift hb x r]
  exact congrArg (cost x r) (unshift x F)

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
