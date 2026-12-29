module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Continuity.Dilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Far

/-! Build the thermal tensor family from unit-time packets.
The derivative bound and continuity of its diagonal follow
from translation and dilation of the measured observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate

open Critical Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {B : Reflection Q} {F : Entries} {D t : ℝ}

open Infrared (cluster)
open Sphere (Translates Follows)

structure Measurements (K : Set (FieldLaw 2)) (D : ℝ) where
  chart : ∀ Q ∈ K, Reflection Q
  tensor : ∀ Q, Q ∈ K → Entries
  positive : 0 < D
  packets : Packets chart tensor D
  translates : ∀ Q hQ i j, Translates (fun n l y => tensor Q hQ n l y i j)
  follows : ∀ Q hQ r, 0 < r → ∀ hR : action (Real.log r) Q ∈ K, ∀ i j,
    Follows Q (fun n l y => tensor Q hQ n l y i j)
      (fun n l y => tensor (action (Real.log r) Q) hR n l y i j) r
  regular : ∀ Q hQ {n : ℕ} (l : Fin n → Fin 2) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → ∀ i j, ContDiffAt ℝ 1 (tensor Q hQ n l y i j) x

variable {P : FieldLaw 2} {G : ℝ → ℝ} {S : LatticeFamily} {η c C : ℝ}
    (d : Measurements (cluster P G) D)
    (hS : IsRawField S) (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (ho : Orbit P G η) (hsub : cluster P G ⊆ family S)

theorem Measurements.shifted (Q : FieldLaw 2) (hQ : Q ∈ cluster P G) (r : ℝ)
    (hr : 0 < r) (hR : action (Real.log r) Q ∈ cluster P G) :
    Rescaled Q r (d.tensor Q hQ) (d.tensor (action (Real.log r) Q) hR) :=
  Sphere.rescaled_of_follows (d.follows Q hQ r hr hR)

theorem Measurements.probes (Q : FieldLaw 2) (hQ : Q ∈ cluster P G) :
    RegularAtProbes (d.tensor Q hQ) :=
  fun p i j _ hi => (d.regular Q hQ p.label _ _ hi i j).differentiableAt one_ne_zero

include hS hg hc hC ho hsub in
theorem Measurements.estimate (Q : FieldLaw 2) (hQ : Q ∈ cluster P G) :
    Estimate (d.chart Q hQ) (d.tensor Q hQ) D := by
  refine Plate.estimate hS hg ho.strict.gap hc hC (hsub hQ) fun r hr => ?_
  have hR := ho.invariant hQ (Real.log r)
  exact ⟨d.chart _ hR,d.tensor _ hR,d.shifted Q hQ r hr hR,d.packets.unit hR⟩

include hS hg hc hC ho hsub in
theorem Measurements.bounds (Q : FieldLaw 2) (hQ : Q ∈ cluster P G) :
    Bounds (d.chart Q hQ) (d.tensor Q hQ) (192*D) :=
  (d.estimate hS hg hc hC ho hsub Q hQ).bounds d.positive (d.translates Q hQ) (d.probes Q hQ)

def Measurements.build : TensorFamily (cluster P G) (192*D) where
  chart := d.chart
  tensor := d.tensor
  bound := d.bounds hS hg hc hC ho hsub
  regular := d.probes
  shift := d.shifted
  diagonal t ht := by
    have : TopologicalSpace.MetrizableSpace (cluster P G) := ho.metrizable
    exact continuous_vector_norm_sq hS hg hc hC ho hsub d.chart d.tensor
      (d.bounds hS hg hc hC ho hsub) d.probes d.shifted
      (d.packets.diagonal hS hg ho.strict.gap hc hsub d.translates d.probes
        (d.bounds hS hg hc hC ho hsub)) t (by linarith only [ht])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate
end
