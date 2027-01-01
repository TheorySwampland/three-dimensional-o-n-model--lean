module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Origin.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Supply.Disk
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A positive Euclidean source away from the disk gives a matched vector in its magnetic sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (reflect point point_apply reflect_apply)
open Cap.Scalar (Test generated generators)
open UniqueCFT.Modular (Cyclic standard)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ A ε : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {d : Scalar.Law Q c Δ} {F : Point 2 → ℝ}
    {X : Lp ℝ 2 Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

open NonGaussian (betaChi)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Level.Even.Sign (antipode)
open Cap.Scalar (Acts Placement)
open Metric

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    [CompleteSpace H] {B L : VonNeumannAlgebra H} {Ω x a : H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
    {G : Ground H} {U V : Motion H} {k : Keeps Q antipode}
    {w : ℂ} {R : ℝ}

theorem disk (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (d : Scalar.Law Q c Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (g : Placement G j U d k)
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} (ha : Fan.Acts (G.net.cut 0) j hm c)
    (hR : 0 < R) (r : Cyclic (planeNet G.net (ball w R)) G.vacuum)
    (t : Cyclic (planeNet G.net (ball w R)).commutant G.vacuum)
    (h : Upper (3-Δ) A F) (hA : 0 < A)
    (ho : Focus.Outside R (Relocate.moved w F))
    (hX : DensityReads d.unit (future.indicator F) X)
    (hx : MemLp (fun z => exp (X z)) 2 Q.toMeasure) :
    ‖j (fieldSource hx)‖ = 1 ∧ ∃ a ∈ generated (generators j c),
      Quarter.Pairs r t (j (fieldSource hx)) a 1 := by
  obtain ⟨_,hb,hl⟩ := id hQ
  have hmirror := Recovery.Plane.mirror_preserving hν hS hl
  have h₀ : 0 ≤ 3-Δ := by linarith only [hΔ.2]
  have hδ : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hp' := zero_lt_one.trans_le (hX.one_le hν hS hb hl hn hΔ d.regular h hx)
  refine ⟨(j.norm_map _).trans (fieldSource_norm hx hp'),?_⟩
  let A' := Relocate.coefficient ‖w‖ A (3-Δ)
  have hA' : 0 < A' := by unfold A' Relocate.coefficient; positivity
  have h' := Relocate.upper (le_refl ‖w‖) h₀ h hA.le
  have hv := Focus.upper hR h₀ h' hA'.le
  have hB := mul_pos hA' (zero_lt_one.trans_le (Inversion.one_le_increase
    (Disk.pole R) (sqrt 2*R) (3-Δ)))
  obtain ⟨Y,hY⟩ := hv.reads d.unit hδ
  have hu' := hY.exp_mem hΔ d.regular hv hB
  have he := Relocate.across d.scales d.conformal d.plane hΔ hR (le_refl ‖w‖) h hA.le hX hY
  exact transmit g hR r t he hx hu'
    (match_source hν hS hp hQ hn d hΔ hmirror g.unit g.angular ha hv hB
      ⟨R/2,half_pos hR,fun _ h₁ h₂ => Focus.gap hR ho h₁ h₂⟩ hY hu')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin
end
