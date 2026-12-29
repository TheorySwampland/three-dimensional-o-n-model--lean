module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Mode
import Mathlib.Tactic.Linarith

/-! The finite letter experiment calibrated at energy three resolves
every higher truncation at the same measured critical point. The
old and new readings agree exactly at cutoff three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Reference Stress
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (place)
open Speed.Depth.Radial.Magnetic.Spin
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Odd (Full)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m n L : ℕ} {v : Model Q Δ m A}
    {ι : Type} [Fintype ι] {l : ι → Fin 2} {f : ι → RealTest}

open Letter.Packet (piece piece_local)
open Equator.Law (dimension)

theorem readings_three (he : Low.Outer v) : readings v 3 = Local.readings he := by
  apply LinearMap.ext
  intro x
  have h₁ := (readings_controlled v 3).read_sum x
  have h₂ := (Local.readings_controlled he).read_sum x
  have h : (fun n => readings v 3 (piece x n)) =
      (fun n => Local.readings he (piece x n)) := by
    funext n i
    obtain ⟨g,hg⟩ := v.representative _ (piece_local x n)
    exact (readings_local v 3 hg i).trans (Local.readings_local he hg i).symm
  rw [h] at h₁
  exact h₁.unique h₂

theorem energy_readings_three (he : Low.Outer v) (d : ℝ) :
    energyReadings (d := d) v 3 = Local.energyReadings (d := d) he := by
  apply LinearMap.ext
  intro x
  funext i
  exact congrFun (DFunLike.congr_fun (readings_three he) x) i.val

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem physical (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Equator.Rigid.Measured ν S p) (hQ : Q ∈ clusterLaws ν S p)
    {v : Model Q (dimension p Q) m A} (hi : Low.Inner v) {T : ℝ} (hT : 3 ≤ T) :
    Inner v T ∧ Outer v T := by
  obtain ⟨h₀,h₁,hf⟩ := Speed.Depth.Radial.Magnetic.Spin.measured hν hS hp hw hQ
  exact calibration hi hf (by linarith) (by linarith) hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
