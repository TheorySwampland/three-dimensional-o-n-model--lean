module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass.Geometry.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Score.Result

/-! Apply the two comparisons on one fixed face. The first
angular discriminator uses only the finite rim. Its final
magnetic representative may use the thickened punctured wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open Recovery (location)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open NonGaussian (betaChi)
open Turn (center level size_limit level_limit face bandAt)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open Forward (Forecast Layout Split letter key letter_on key_measurable indexed_forecast)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι} {R : ℕ → Set Site}

open Turn (insideRadius outsideRadius closedWall openWall ring hole wing boxAt localBox)

namespace Design

variable {V : Set (Point 2)} (f : Design Q t w s)
include f

variable {Γ : Type*} [AddCommGroup Γ] {Z : ι → Γ → Pair} {χ : Γ}

theorem detect (h : Realizes ν S p u Q) (hS : IsRawField S)
    (hj : Tendsto j (W : Filter ι) atTop)
    (hV : closedWall t w ⊆ V) (hv : V ⊆ openWall t w)
    (hχ : χ ≠ 0) (hc : Contest W Z χ (boxAt t u ∘ j))
    (hl : Recovers h W j t (face h t w s ∘ j) (Turn.zone h t w ∘ j))
    (hr : Recovers h W j t (ring h t w s ∘ j) (Turn.zone h t w ∘ j))
    (ht : Recovers h W j t (Collar.table h V ∘ j) (Collar.table h V ∘ j))
    (hu : Dominates W (localBox h t w s ∘ j) (fun _ => vacuum)
      (fun i => (fieldMeasure (Z i χ)).toMeasure))
    (hm : StepDensity h W j (complete h W j t hS (face h t w s ∘ j))
      (remote h t w s (wing h t w s) ∘ j) (whole h t w s (wing h t w s) ∘ j)
      (reference (bandAt h t w s) (wing h t w s) ∘ j) (fun _ => vacuum))
    (hd : Dominates W (whole h t w s (wing h t w s) ∘ j)
      (reference (bandAt h t w s) (wing h t w s) ∘ j) (fun i => (fieldMeasure (Z i χ)).toMeasure))
    (hq : Dominates W (whole h t w s (extra h t w s V) ∘ j)
      (reference (ring h t w s) (extra h t w s V) ∘ j)
      (fun i => (fieldMeasure (Z i χ)).toMeasure)) :
    Clear h W j (fun i => Z i χ) t := by
  have hD : ∀ᶠ i in (W : Filter ι), (Wall.rim ((boxAt t u ∘ j) i) : Set Site) ⊆
      (whole h t w s (wing h t w s) ∘ j) i := by
    refine .of_forall fun i x hx => ?_
    by_cases he : x ∈ face h t w s (j i)
    · exact .inl he
    exact .inr ⟨hx,he⟩
  have hs := Score.angular hc hχ hD
  have hL : ∀ᶠ i in (W : Filter ι), (face h t w s ∘ j) i ⊆ (Turn.zone h t w ∘ j) i := by
    filter_upwards [hj.eventually (Turn.face_small h f.pos f.width f.upper)] with i hi
    exact hi.trans (Set.preimage_mono (Metric.closedBall_subset_ball (by linarith only [f.width])))
  have : ∀ i, IsProbabilityMeasure ((reference (bandAt h t w s) (wing h t w s) ∘ j) i) := by
    intro i
    dsimp only [Function.comp_apply,reference]
    infer_instance
  exact Score.clear_of_score (H := hold (ring h t w s) (extra h t w s V) ∘ j)
    hS (complete_on hS) hs hm hd (hj.eventually (f.compatible h hV hv)) hq hL hl hr ht
    (hu.smaller (.of_forall fun _ => Set.subset_union_right))

end Design
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Pass
end
