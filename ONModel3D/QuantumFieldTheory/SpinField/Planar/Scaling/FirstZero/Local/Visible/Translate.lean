module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Shift.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Motion

/-! Translating the two source windows and the marked probe together
preserves every coefficient of the pencil, hence its first parameter
and the response at that parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical Collision Pencil QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe)
open List (replicate)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {U : Return.Tail} {A : Source} {x : Point 2}

private theorem shift_coeff (h : Orbit.Sample ν S z μ Δ U) (a : Point 2)
    (A : Source) (f : RealTest) :
    coeff μ (shift a A) (shiftProbe a f) = coeff μ A f := by
  funext j k
  have he := h.moment_translate a (replicate j (A 0) ++ replicate k f)
    (replicate (j+k) (A 1))
  simp only [List.map_append, List.map_replicate] at he
  simp only [coeff, Pencil.word, shift, he]

theorem first_shift (h : Orbit.Sample ν S z μ Δ U) (ha : Valid A) (a : Point 2) :
    first μ (shift a A) = first μ A := by
  have hs : Valid (shift a A) := fun i =>
    ⟨(ha i).1.comp_homeomorph (Homeomorph.subRight a), fun x => (ha i).2 (x - a)⟩
  rw [first_eq_leading, first_eq_leading]
  apply congrArg leading
  funext t
  rw [← series_sq h.regular hs, ← series_sq h.regular ha,
    ← row_zero μ (shift a A) (shiftProbe a (A 0)), shift_coeff h, row_zero]

theorem Visible.translate (hv : Visible μ A x) (h : Orbit.Sample ν S z μ Δ U)
    (ha : Valid A) (a : Point 2) : Visible μ (shift a A) (x + a) := by
  obtain ⟨f,c,hf,hc,he⟩ := hv
  refine ⟨_,c,shift_concentrates a hf,hc,fun n => ?_⟩
  rw [position, first_shift h ha, response, shift_coeff h]
  exact he n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
