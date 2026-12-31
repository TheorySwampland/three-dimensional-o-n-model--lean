module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual

/-! A single physical unitary exchanges opposite source strengths, fixes the vacuum and preserves every planar region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Rigid.Special.Axis
open Loop.Time.Light.Plane (nested_le localNet)
open Selection.Speed (spacing)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open UniqueCFT.Modular.Inclusion (Ground)

def Symmetric {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : Ground H) (ξ : ℝ → H) (_ : ℝ → ℝ) (_ : ℝ) : Prop :=
  ∃ V : Motion H, V G.vacuum = G.vacuum ∧ (∀ T, V (ξ T) = ξ (-T)) ∧
    ∀ A, conjugate V (planeNet G.net A) = planeNet G.net A

theorem symmetry {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P Symmetric := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have he : ∀ n, ((spacing ∘ t) n).val = (Real.exp (t n))⁻¹ := fun n => Real.exp_neg (t n)
  refine ⟨shift hν hW (ht.mono_left hu),shift_vacuum hν hW (ht.mono_left hu),fun T => ?_,fun A => ?_⟩
  · have h := embedded r hν hS ha hl hn hu hW ht he (Sphere.source hν hS hp hP hs T)
    rw [source_map] at h
    exact h
  have g := Trace.actual_grid hν hS ha hl hn hu hW ht he
  have h : planeNet G.net A = localNet hν (nested_le U hW) (ht.mono_left hu) (interior A) :=
    (planeNet_open G.net (isOpen_interior (s := A))).symm.trans (g.plane isOpen_interior)
  rw [h]
  exact image hν hW (ht.mono_left hu) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
