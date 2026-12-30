module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Report.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Support

/-! The trial and the comparison on the entire table. A common
exterior estimate controls the envelope and the retained law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open Recovery.Block (Contains Generates)
open Recovery.Cell (read Row)
open Metric (ball)
open Turn (center level)
open Selection.Network.Eliminate.Origin.Outside (turn turn_preserving turn_embedding)
open scoped Classical Topology

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {t w s d a : ℝ} {D E : Set (Point 2)} {b c : ℕ → Recovery.Cut}
    {U : Ultrafilter ℕ} {m k : ℕ} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
    {P : ι → Pair} {W : Ultrafilter ι}

theorem both {r : ℝ} (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hj : Tendsto j (W : Filter ι) atTop)
    (hw : 0 < w) (ht : 16*w < t) (hs : Turn.Regular Q w s) (hs' : s ∈ Set.Ioo (5:ℝ) 6)
    (hm : ∀ᶠ i in (W : Filter ι), 0 < ((fieldMeasure (P i)).mass : ℝ))
    (hp : Accepts h W j t w s P)
    (hz : ∀ᶠ i in (W : Filter ι), DependsOn (P i).source
      (Collar.table h (ball (center t) (w/2)) (j i)))
    (hr : r ≤ Turn.insideRadius w s)
    (he : Dominates W (fun i => (Collar.table h (ball (center t) r) (j i))ᶜ)
      (fun _ => vacuum) (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure)) :
    Patch.Trial h W j t (Turn.face h t w s ∘ j) (Turn.remote h t w ∘ j)
      (Turn.bandAt h t w s ∘ j) (Turn.extended t u ∘ j) P ∧
    Dominates W (Turn.extended t u ∘ j)
      (fun i => replaced (Turn.kept h t w s (j i)) (Turn.ring h t w s (j i)))
      (fun i => (normalizedLaw (fieldMeasure (P i))).toMeasure) := by
  have hi : Turn.insideRadius w s < w/2 := by
    unfold Turn.insideRadius
    linarith only [mul_lt_mul_of_pos_right hs'.1 hw,hw]
  have ho : 5*w/2 < Turn.outsideRadius w s := by
    unfold Turn.outsideRadius
    linarith only [mul_lt_mul_of_pos_right hs'.1 hw,hw]
  have ho' : Turn.outsideRadius w s < 3*w := by
    unfold Turn.outsideRadius
    linarith only [mul_lt_mul_of_pos_right hs'.2 hw]
  have ht' : 0 < t := by linarith
  have hd := Turn.dominates_kept hj (by linarith : Turn.insideRadius w s < Turn.outsideRadius w s)
    ht' (by linarith) hr he
  have he' := he.smaller (E := fun i => (Collar.table h (ball (center t) (w/2)) (j i))ᶜ)
    (.of_forall fun _ => Set.compl_subset_compl.mpr
      (Set.preimage_mono (Metric.ball_subset_ball (hr.trans hi.le))))
  have hu := trial h hν hS hQ hj hw ht hs (by linarith) ho ho' hm hp hz he'
  refine ⟨hu,trial_direct hS (H := Turn.kept h t w s ∘ j) (J := Turn.ring h t w s ∘ j)
    (.of_forall fun i => Turn.layers h t (by linarith) (by linarith) (j i)) hu hm ?_⟩
  exact hd.smaller (.of_forall fun _ => Set.inter_subset_right)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
