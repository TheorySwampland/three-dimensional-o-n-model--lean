module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Spherical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hemisphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

/-! The hemisphere entropy formula on the physical wedge. The bounded
trace actions and the angular integral of their limit all use the
original magnetic normalization of the same physical grid. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set
open Selection.Speed (spacing)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}

theorem relative_wedge (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G ξ F _ => ∀ T,
      IntegrableOn (integrand (score (G.net.cut 0) (expect (ξ T)) (expect G.vacuum))) (Ioi 0) ∧
      relative (G.net.cut 0) (expect (ξ T)) (expect G.vacuum) = T * deriv F T - F T) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY T
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  let L := j r hν hS ha hl hn hu (nested_le U hW) ht he
  have hj : L (Planar.Recovery.Plane.vacuum P) = G.vacuum :=
    j_vacuum r hν hS ha hl hn hu (nested_le U hW) ht he
  obtain ⟨_,_,hm,-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hP
  have hΔ := prepare_dimension hν hS hp hP hd
  have g := Sphere.calibrate hν hS hp hP hd
  obtain ⟨Y,Z,σ,hσ,hZ,hb,hx,hi⟩ := hemisphere_ray hν hS hp hP hm.1 g.2.1 g.2.2 hΔ
  have hact (n : ℕ) : RayAction (G.net.cut 0) L (Z n) :=
    RayReading.action r hν hS ha hl hn hu hW ht he hp hP K (hZ n)
      ((Hemisphere.window (3-Δ) n).flatTest_inside _ ⟨(half_pos Real.pi_pos).le,half_le_self Real.pi_pos.le⟩)
  exact relative_half g.2.1 g.2.2 g.1 hν hS ha hl hn hj
    (angleReach r hν hS ha hl hn hu hW ht he hp hP) hact hσ hb hx hi T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Polar
