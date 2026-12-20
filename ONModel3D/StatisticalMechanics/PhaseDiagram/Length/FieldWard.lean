module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CoordinateTilt
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FreeWard
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Invariant

/-! The field variance bound in continuity/sphere.md, lines 27–32.
At zero auxiliary field the comparison can read the field axis itself,
while the Ward identity uses the marked axis as its unused coordinate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory ProbabilityTheory
open QuantumFieldTheory.SpinField.Critical.Charge
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ}
  {i j : Fin N} {u v : Residual i j} {g : T → Transverse i j → ℝ}

theorem variance_field_le_mean (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (huv : u ≠ v) (hg : IsChargeWeight i j g)
    (hgu : ∀ a (x y : Transverse i j), x u = y u → g a x = g a y)
    (h : T → ℝ) (hh : ∀ a, 0 ≤ h a) :
    let ρ := (backgroundLaw β π hg).toMeasure.tilted (axisSum v.val h)
    variance (axisSum v.val h) ρ ≤ ∫ η, axisSum v.val h η ∂ρ := by
  have hv : u.val ≠ v.val := fun he => huv (Subtype.ext he)
  have hinv := integral_backgroundLaw_planeTurn β π hg u hgu u.property.1 hv
  have hc := variance_coordinateTilt_le hij hβ π hg v v h hh h 0
  have hw := integral_free_axis_sq (backgroundLaw β π hg)
    v.property.1.symm u.property.1.symm hv.symm hinv h h 0
  simp only [zero_mul,add_zero] at hc hw
  exact hc.trans_eq hw

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
