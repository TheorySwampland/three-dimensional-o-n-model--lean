module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sides
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Cylinder vectors of the infinite time-zero plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Row hit)

abbrev Whole (ν : ProbabilityMeasure (SpinConfiguration 2)) :=
  ↥(lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure)

instance whole_complete (ν : ProbabilityMeasure (SpinConfiguration 2)) : CompleteSpace (Whole ν) := by
  let : Fact (Recovery.Plane.face ≤ inferInstanceAs (MeasurableSpace (SpinConfiguration 2))) :=
    ⟨Recovery.Plane.face_le⟩
  exact inferInstanceAs (CompleteSpace (lpMeas ℂ ℂ Recovery.Plane.face 2 ν.toMeasure))

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) {s t : Finset Bit}

def atom (x : Row s) : Whole ν :=
  ⟨indicatorConstLp 2 (Recovery.Plane.face_le _ (Equator.Plane.Bridge.observed_hit x))
      (measure_ne_top ν.toMeasure _) (1 : ℂ),
    mem_lpMeas_indicatorConstLp Recovery.Plane.face_le (Equator.Plane.Bridge.observed_hit x)
      (measure_ne_top ν.toMeasure _)⟩

theorem atom_ae (x : Row s) : ⇑(atom ν x).val =ᵐ[ν.toMeasure] (hit x).indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn (hs := Equator.Plane.Bridge.measurable_hit x) (hμs := measure_ne_top ν.toMeasure _)

theorem atom_inner (x : Row s) (y : Row t) :
    inner ℂ (atom ν x) (atom ν y) = ((data ν).toMeasure.real (cylinder x ∩ cylinder y) : ℂ) := by
  change inner ℂ (atom ν x).val (atom ν y).val = _
  simp only [atom,L2.inner_indicatorConstLp_one_indicatorConstLp_one,← Equator.Plane.Bridge.entry]
  rfl

theorem atom_orthogonal {x y : Row s} (h : x ≠ y) : inner ℂ (atom ν x) (atom ν y) = 0 := by
  have he : cylinder x ∩ cylinder y = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hw =>
    h (hw.1.symm.trans hw.2)
  rw [atom_inner,he]
  simp

theorem atom_self (x : Row s) : inner ℂ (atom ν x) (atom ν x) = (UniqueCFT.Entropy.weight (data ν) x : ℂ) := by
  rw [atom_inner,inter_self,UniqueCFT.Entropy.weight]

theorem atom_empty (x : Row (∅ : Finset Bit)) : (atom ν x).val = Lp.const 2 ν.toMeasure (1 : ℂ) := by
  have hc : ⇑(Lp.const 2 ν.toMeasure (1 : ℂ)) =ᵐ[ν.toMeasure] fun _ => (1 : ℂ) :=
    Lp.coeFn_const 2 ν.toMeasure (1 : ℂ)
  apply Lp.ext
  filter_upwards [atom_ae ν x,hc] with σ hσ hσ'
  rw [hσ,hσ']
  simp [hit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
