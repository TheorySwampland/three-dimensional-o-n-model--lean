module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Input

/-! The ambient axial reading and the relative estimate rule out a heated orbit of vanishing mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Axis.Scalar Axis.Scalar.Root.Gaussian Axis.Scalar.Ambient
open UniqueCFT.Modular.Inclusion (Ground)
open Infrared (cluster)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} {G : ℝ → ℝ} {η c C : ℝ}

/-- Both magnetic pulses and the degree-eight axial reading are realized on
the given heated family. The embedding of the magnetic space may be proper. -/
def SurfaceLaw (S : LatticeFamily) : Prop :=
  ∀ {η c C : ℝ}, Growth η c C → 0 < η → 0 < c → 0 < C →
  ∀ Q ∈ family S, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (N : Ground E),
      Extension N ∧ MagneticPulses Q N ∧
      ∀ {K : Set (FieldLaw 2)} {H : ℝ} (d : Design), 0 ≤ H → d.Settled S K H 0 1 →
        d.Screened → Q ∈ K → ∀ {F : Entries}, F = d.limitTensor S Q →
        Plate.Euclidean Q F → ∀ (B : Reflection Q) (D : ℝ), 0 < D →
        Plate.Estimate B F D → ∀ h : Bounds B F (192*D), Axis.Scalar.Ambient.Reading h

theorem axis_of_surface (ht : Current.BoundedTwist) (hS : IsRawField S) (hs : SurfaceLaw S)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C) (ho : Orbit P G η)
    (hsub : cluster P G ⊆ family S) :
    ∀ Q ∈ cluster P G, Scales Q (axisDimension Q) ∧ Conformal (componentKernel Q) (axisDimension Q) := by
  let B := fun Q (hQ : Q ∈ cluster P G) => Classical.choice (Reflection.of_family hS (hsub hQ))
  obtain ⟨d,H,D,m,hH,hd,hsc,_,hm,he⟩ := Design.plates ht hS hg hc hC ho hsub B
  refine fun _ hQ => Axis.Scalar.Ambient.endpoint m hS hg hc hC ho hsub he ?_ hQ
  intro R hR
  obtain ⟨E,_,_,_,N,hext,hp,hread⟩ := hs hg ho.strict.gap hc hC R (hsub hR)
  refine ⟨E,_,_,_,N,hext,hp,fun _ => ?_⟩
  have ht' := congrArg (fun x : ∀ Q, Q ∈ cluster P G → Entries => x R hR) hm
  exact hread d hH hd hsc hR ht' (he R hR) (m.chart R hR) D m.positive
    (m.estimate hS hg hc hC ho hsub R hR) (m.bounds hS hg hc hC ho hsub R hR)

theorem tensors_of_surface {hS : IsRawField S} (b : Heated.Insertion.Base ν S hS p)
    (he : Heated.Rigid.RelativeEstimate ν S p) (hs : SurfaceLaw S) : Tensors ν S p := by
  intro u Q P h hz _ η C _ _ hC hpow ho hsub
  have hC' := zero_lt_one.trans_le hC
  have hT := b.recovers.tendsto_T b.free b.nonzero
  have hend := axis_of_surface Current.bounded_twist hS hs hpow.growth (inv_pos.mpr hC') hC' ho hsub
  exact (he u Q P h hz η ho
    (Heated.Rigid.large_of_endpoint b.free hS b.nonzero h hT hz ho hpow.growth
      (inv_pos.mpr hC') hC' hend)).elim

theorem input_of_surface {hS : IsRawField S} (b : Heated.Insertion.Base ν S hS p)
    (he : Heated.Rigid.RelativeEstimate ν S p) (hs : SurfaceLaw S) :
    Uniqueness.ThermalInput ν S p hS :=
  Heated.Rigid.input_of_estimate b (tensors_of_surface b he hs) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
