module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Clock.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Complement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Disk.Expect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rotation.Actual

/-! The same spherical reflection fixes all source vectors and
interchanges complementary disks. The modular expectation is evaluated
on precisely the standard spaces of these plane algebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction NonGaussian
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open Rigid.Special.Axis
open Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (common)
open Planar.Recovery.Plane.Embedding (j)
open Thermal.Dose.Transport.Physical (disc_disk disk disk_standard)
open Disk (double_standard)
open Selection.Speed (spacing)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Paired (G : Ground H) (ξ : ℝ → H) : Prop :=
  ∃ J : Conjugation H, J.act G.vacuum = G.vacuum ∧ (∀ T, J.act (ξ T) = ξ T) ∧
    ∀ b : ℝ, 0 < b → J.image (planeNet G.net (Metric.ball 0 b)) =
      (planeNet G.net (Metric.ball 0 (4/b))).commutant

def Energy (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ : ℝ) : Prop :=
  ∀ T b : ℝ, 0 < b → ∃ h : StandardAt (planeNet G.net (Metric.ball 0 b)) G.vacuum,
    ∃ D, HasDerivAt (fun t => motion (standard h.1 h.2) t (ξ T)) D 0 ∧
      ⟪ξ T,D⟫_ℂ = Complex.I * ((((b-4/b)/2) * (Δ/(3*π) * (T * deriv F T)) : ℝ) : ℂ)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2} (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem disk_pair :
    OnSource hν hS hp P (fun G ξ F Δ => Paired G ξ ∧ Energy G ξ F Δ) := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  let J := j r hν hS ha hl hn hu (nested_le U hW) ht he
  let C := Dilation.Reality.plane hν (nested_le U hW) (ht.mono_left hu)
  let ψ := fun T => J (Sphere.source hν hS hp hP hd T)
  let B := mirror (double_standard G two_pos)
  have hf := (Rigid.Special.Interior.system hν hS hp hP hd hc).covariance
  have hB (T : ℝ) : B.act (ψ T) = ψ T := by
    have hξ : C.act (ψ T) = ψ T := (Disk.Path.j_star r hν hS ha hl hn hu (nested_le U hW)
      ht he _).trans (congrArg J (Disk.source_real hd hν hS hp hP T))
    have hh := Disk.physical_radius r hν hS ha hl hn hu hW ht he hp hd hf K hD hY two_pos
      (Sphere.source hν hS hp hP hd T)
    change B.act (C.act (ψ T)) =
      J (Disk.Path.atRadius hd hf (common hν hS ha hl hn) two_pos (Sphere.source hν hS hp hP hd T)) at hh
    rw [hξ,Disk.Rotation.centred,Disk.source_fixed hd hf (common hν hS ha hl hn) hν hS hp hP 0 two_pos
      (by norm_num) T] at hh
    exact hh
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  have hN (b : ℝ) : planeNet G.net (Metric.ball 0 b) = disk G b :=
    (g.plane Metric.isOpen_ball).trans (disc_disk hν hS ha hl hn hu hW ht he b)
  obtain ⟨R,hR⟩ := Dilation.physical_space hν hS ha hl hn hu hW ht he K
  obtain ⟨h,-⟩ := Dilation.physical_dilates hν hS ha hl hn hu hW ht he K hD hY
  constructor
  · refine ⟨B,modularConjugation_vacuum _ _,hB,fun b hb => ?_⟩
    rw [hN,hN]
    exact Arc.opposite hR h hb
  intro T b hb
  have hs : StandardAt (planeNet G.net (Metric.ball 0 b)) G.vacuum := by
    rw [hN]
    exact disk_standard h hb
  have hs' : standard hs.1 hs.2 = standard (disk_standard h hb).1 (disk_standard h hb).2 := by
    refine StandardSubspace.ext ?_
    change localSpace (planeNet G.net (Metric.ball 0 b)) G.vacuum = localSpace (disk G b) G.vacuum
    rw [hN]
  obtain ⟨hm,hp'⟩ := generator r hν hS hp ha hl hn hd hu hW ht he hR hc T
  obtain ⟨D,h₁,h₂⟩ := Arc.disk_deriv hR h hm (hB T) hb
  rw [hp'] at h₂
  rw [← hs'] at h₁
  refine ⟨hs,D,h₁,?_⟩
  exact h₂

theorem disk_energy : OnSource hν hS hp P Energy := by
  intro hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  exact (disk_pair hν hS hp hP Δ hd hc t ht hl hn U hu W hW ρ hρ x X r K hD hY).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap
