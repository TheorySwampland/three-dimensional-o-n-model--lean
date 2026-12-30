module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Action

/-! The vacuum multiplied by a table has an explicit expansion in
the normalized finite-volume coordinates of its own temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open UniqueCFT.Entropy Finset
open Equator.Loop.Time
open Equator.Plane (data)
open Planar.Recovery.Plane.Hole (Reading)
open Planar.Recovery.Plane.Hole.Reading (multiplier rowMultiplier)
open Planar.Recovery.Plane

def waveVector (β : Band) (r : Reading) (p : Light.Index) : Light.Wave.Layer p :=
  Hole.Project.read (data (sample β p.2.1)) (Light.Patch.total p) (r.wave p)

theorem waveVector_eq (β : Band) (r : Reading) (p : Light.Index) :
    waveVector β r p = ∑ x : UniqueCFT.Entropy.Pattern r.s, (r.f x : ℂ) • sampleAtom β p x := by
  ext z
  change (waveVector β r p).ofLp z =
    (∑ x : UniqueCFT.Entropy.Pattern r.s, (r.f x : ℂ) • sampleAtom β p x).ofLp z
  by_cases h : r.s ⊆ Light.Patch.total p
  · have hcoord (x : UniqueCFT.Entropy.Pattern r.s) :
        (((r.f x : ℂ) • sampleAtom β p x).ofLp z) =
          (r.f x : ℂ) * (if Light.Wave.restrictBits h z = x then Light.Wave.full (data (sample β p.2.1)) (Light.Patch.total p) z else 0) := by
      rw [sampleAtom, dite_eq_left h]
      rfl
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [hcoord, waveVector, Hole.Project.read_apply, Reading.wave, dite_eq_left h]
    rw [sum_eq_single (Light.Wave.restrictBits h z)]
    · simp only [ite_true]
      change ((r.f (Light.Wave.restrictBits h z) *
        Real.sqrt (UniqueCFT.Entropy.weight (data (sample β p.2.1)) z) : ℝ) : ℂ) = _
      rw [Complex.ofReal_mul]
      rfl
    · intro x _ hx
      simp [hx.symm]
    · simp
  · simp [waveVector, Hole.Project.read_apply, Reading.wave, h, sampleAtom]

def waveSeq (β : ℕ → Band) (r : ℕ → Reading) : Light.Ultra.sections Light.Wave.Layer :=
  ⟨fun p => waveVector (β p.1) (r p.1) p, 1, fun p =>
    Hole.Project.norm_read_le_one _ _ ((r p.1).abs_wave_le_one p)⟩

theorem multiplier_state (β : ℕ → Band) (a : ℕ → Reading) (V : Ultrafilter Light.Index) :
    Light.Ultra.operator V (multiplier a) (Light.Ultra.vector V (state β)) =
      Light.Ultra.vector V (waveSeq β a) := by
  rw [Light.Ultra.operator_vector]
  apply Light.Ultra.vector_eq
  refine .of_forall fun p => ?_
  rw [Light.Ultra.act_apply]
  change rowMultiplier a p ((state β).val p) = waveVector (β p.1) (a p.1) p
  ext x
  change (rowMultiplier a p ((state β).val p)).ofLp x = (waveVector (β p.1) (a p.1) p).ofLp x
  rw [rowMultiplier, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, waveVector,
    Hole.Project.read_apply, Complex.ofReal_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Margin
end
