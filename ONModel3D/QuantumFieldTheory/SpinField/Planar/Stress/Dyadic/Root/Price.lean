module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ArrayPrediction

/-! The common projection factor is independent of the mesh and of
the choice of polarization. It is paid after the cancellation of all
the marked changes at a common cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian Displacement

def projectionFactor : ℝ := max 1 (max (projectCost .diagonal) (projectCost .shear))

theorem projectionFactor_pos : 0 < projectionFactor :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem projectCost_le (p : Part) : projectCost p ≤ projectionFactor := by
  apply le_trans _ (le_max_right _ _)
  cases p
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem RawArrayBound.total_bounded {ν : Grid.Law} {r : ℕ} {A : Site → Observable} {H : ℝ}
    (h : RawArrayBound ν r A H) : IsBoundedObservable (total r A) := by
  rw [total,← Finset.sum_coe_sort]
  have he : (∑ u : ↥(box r), A u.val) = fun σ => ∑ u : ↥(box r), A u.val σ := by
    funext σ
    rw [Finset.sum_apply]
  rw [he]
  exact IsBoundedObservable.sum (fun u : ↥(box r) => A u.val) fun u => h.bounded u.val u.property

theorem RawArrayBound.prediction {ν : Grid.Law} {r : ℕ} {A : Site → Observable} {H B : ℝ}
    (h : RawArrayBound ν r A H) (p : Part) {E : Observable}
    (hp : Fixed.prediction E r + Fixed.prediction (total r A) r ≤ B) :
    Fixed.prediction E r + Fixed.prediction (total r (projectArray p A)) r ≤
      projectionFactor * B := by
  have hs := (InBox.sum h.localize).dependsOn
  rw [← project_total p h.bounded]
  refine le_trans (add_le_add le_rfl (prediction_project_le p h.total_bounded hs)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp projectionFactor_pos.le)
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left (prediction_nonneg _ _) (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (projectCost_le p) (prediction_nonneg _ _))

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {p : Part} {r : ℕ} {H : ℝ}

theorem raw_difference
    (h : ∀ b, PlanBound (N.palmLaw b).toMeasure ν r (N.changes W ν p b) H)
    (hb : ∀ b, ∀ u ∈ box r, ∃ C : ℝ, ∀ ω σ, |N.changes W ν p b ω u σ| ≤ C) :
    RawArrayBound ν r (N.difference W ν p) (N.intensity true * H + N.intensity false * H) :=
  ((h true).raw (N.intensity_pos true).le (hb true)).sub
    ((h false).raw (N.intensity_pos false).le (hb false))

theorem total_difference
    (h : ∀ b, PlanBound (N.palmLaw b).toMeasure ν r (N.changes W ν p b) H) :
    let Z := fun b => N.intensity b • mean (N.palmLaw b).toMeasure
      (fun ξ => total r (N.changes W ν p b ξ))
    total r (N.difference W ν p) = Z true - Z false := by
  rw [difference,total_sub,restored,restored,total_restore _ (h true).finite,
    total_restore _ (h false).finite]

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
