module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Redraw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Append a block to a fixed read prefix. Its failure level may be
resampled independently. The terminal branch adds no tag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale
open Trial.Magnetic (Tag)
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U V : Finset Site}
    {F : Finset Tag → ℝ} {E A : ℝ}

def readPrice (U : Finset Site) (F : Finset Tag → ℝ) (S : Finset ↥(t.B U)) :=
  ∫ ω, ∫ z, F (t.record U ω z S) ∂t.exits U ∂(t.law U).toMeasure

namespace MagneticPrice

variable {t} (p : t.MagneticPrice U V F E A)

def fee (S : Finset ↥(t.B U)) (ω : t.Ω U) (z : t.Stops U) (b : ↥(t.B U)) :=
  ∑ i ∈ range t.f, t.weight i *
    ∑ x ∈ V, p.H (t.record U ω z S) x * windowMass (location t.r ω b) (t.length i) x

variable {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

theorem one_exit (hb : b ∉ S) (ω : t.Ω U) (z : t.Stops U) :
    (∫ j, F (t.record U ω (Function.update z b j) (insert b S)) ∂t.firstExit.toMeasure) ≤
      F (t.record U ω z S) + E + p.fee S ω z b := by
  let L := t.record U ω z S
  let g (i : ℕ) := if i < t.f then (t.tag U ω b i).2.2^2 *
    ∑ x ∈ V, p.H L x * windowMass (location t.r ω b) (t.length i) x else 0
  have h (j : t.StopIndex) : F (t.record U ω (Function.update z b j) (insert b S)) ≤
      F L + E + g j.val := by
    rw [t.record_insert hb]
    unfold g
    split
    · exact p.single L (p.record_inside ω z S) ω b _ ‹_› (t.tag_fresh hb)
    · rw [add_zero]
      exact le_add_of_nonneg_right p.error
  refine (integral_mono Integrable.of_finite Integrable.of_finite h).trans_eq ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,
    one_smul,t.firstExit_average g,show g t.f = 0 from ite_eq_right (lt_irrefl _),mul_zero,
    add_zero]
  refine congrArg (F L + E + ·) (sum_congr rfl fun i hi => ?_)
  unfold g
  rw [stopWeight,ite_eq_left (mem_range.mp hi),ite_eq_left (mem_range.mp hi),← mul_assoc]
  rfl

theorem append (hb : b ∉ S) :
    t.readPrice U F (insert b S) ≤ t.readPrice U F S + E +
      ∫ ω, ∫ z, p.fee S ω z b ∂t.exits U ∂(t.law U).toMeasure := by
  have h (ω : t.Ω U) :
      (∫ z, F (t.record U ω z (insert b S)) ∂t.exits U) ≤
        (∫ z, F (t.record U ω z S) ∂t.exits U) + E + ∫ z, p.fee S ω z b ∂t.exits U := by
    rw [← t.redraw_exit b (fun z => F (t.record U ω z (insert b S)))]
    refine (integral_mono Integrable.of_finite Integrable.of_finite
      (fun z => p.one_exit hb ω z)).trans_eq ?_
    rw [integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul]
  refine (integral_mono Integrable.of_finite Integrable.of_finite h).trans_eq ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,one_smul]
  rfl

end MagneticPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
