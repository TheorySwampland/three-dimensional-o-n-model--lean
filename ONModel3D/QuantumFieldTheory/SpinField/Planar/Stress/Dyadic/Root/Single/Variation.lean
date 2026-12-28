module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single.Region

/-! The change in the posterior on the short tuples is bounded by the
variation between the two spin regions in the smaller window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Posterior

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {b : Bool} {x : Point 2} {g : SpinGroup 3} {L R E : ℝ} {n : ℕ}

theorem single_close (hL : 1 ≤ L) (hle : L ≤ N.depth b)
    (h : N.annularTV W ν b L L 1 x g ≤ E) (n : ℕ) :
    Trim.MeanClose Height.law.toMeasure (N.fixed W ν b (N.depth b) x g)
      (N.fixed W ν b L x g) (Grid.Net.includeIndex N.k hle) ν L n E := by
  let e := Grid.Net.includeIndex N.k hle
  let T := N.fixed W ν b (N.depth b) x g
  let U := N.fixed W ν b L x g
  have ht (η : Height.Label) : Trim (T η) (U η) e L :=
    (Grid.Net.trim_table W ν (Grid.heights N.k N.D) N.hk (N.length_four b)
      hL hle (x,g,η)).mono (by linarith)
  rintro i ⟨η,hi⟩ f
  refine Trim.mean_variation_tv Height.law.toMeasure ν e
    (N.measurable_fixed W ν b (N.depth b) x g) (N.measurable_fixed W ν b L x g)
    (fun η => (ht η).signal) i f (fun η => ((ht η).tuple_eq i f).symm)
    (A := N.singleBand b L 1 true) (B := N.singleBand b L 1 false) ?_ ?_ h
  · intro θ
    have hu (k) : N.support b x g (i k) ⊆ N.singleBand b L 1 true :=
      N.support_near (by simpa using hL) (by simpa using N.relative_included W hi k)
    have hh (k) := N.fixed_support W hle ν x g θ (i k)
    exact Height.Endpoint.tuple_depends (fun k a => ((hh k).1 a).mono (Finset.coe_subset.mpr (hu k)))
      (fun k a => ((hh k).2 _ a).mono (Finset.coe_subset.mpr (hu k)))
  · intro θ j hj a
    have hu : N.support b x g j ⊆ N.singleBand b L 1 false :=
      N.support_far (by simpa using hL)
        (by simpa only [mul_one] using N.omitted_relative hL hle g hj)
    exact ((N.fixed_support W (b := b) le_rfl ν x g θ j).1 a).mono
      (Finset.coe_subset.mpr hu)

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
