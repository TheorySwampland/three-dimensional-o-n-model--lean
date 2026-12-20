module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CoordinateTilt
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Invariant
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.TwoWard
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FreeWard
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Posterior

/-! A fixed record gives a variance comparison for every signed
coefficient vector. Only the background field is nonnegative.
Three observed axes and the two free axes are kept distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open ProbabilityTheory Critical.Charge

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {β : ℝ}
  {i j : Fin N} {u v z : Residual i j} {g : T → Transverse i j → ℝ}

theorem variance_signed_le (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z) (hg : IsChargeWeight i j g)
    (hgu : ∀ a (x y : Transverse i j), x u = y u → g a x = g a y)
    (h : T → ℝ) (hh : ∀ a, 0 ≤ h a) (b : T → ℝ) :
    let ρ := (backgroundLaw β π hg).toMeasure.tilted (axisSum v.val h)
    variance (axisSum v.val b) ρ ≤ ∫ η, (axisSum z.val b η)^2 ∂ρ := by
  let μ := backgroundLaw β π hg
  have hv : u.val ≠ v.val := fun he => huv (Subtype.ext he)
  have hz : u.val ≠ z.val := fun he => huz (Subtype.ext he)
  have hvz' : v.val ≠ z.val := fun he => hvz (Subtype.ext he)
  have hiv := v.property.1.symm
  have hiz := z.property.1.symm
  have hi : Integrable (fun η => Real.exp (axisSum v.val h η)) μ.toMeasure :=
    (continuous_axisSum v.val h).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  let ρ : ProbabilityMeasure (T → Spin N) :=
    ⟨μ.toMeasure.tilted (axisSum v.val h),isProbabilityMeasure_tilted hi⟩
  have hρ (s : ℝ) : ρ.toMeasure.tilted (fun η => s * axisSum z.val b η) =
      μ.toMeasure.tilted (fun η => axisSum v.val h η + s * axisSum z.val b η) :=
    tilted_tilted hi _
  have ha := integral_backgroundLaw_planeTurn β π hg u hgu
      (k := i) (l := z.val) u.property.1 hz
  have hc := integral_backgroundLaw_planeTurn β π hg u hgu
      (k := i) (l := v.val) u.property.1 hv
  have hw := two_ward μ hvz'.symm (integral_backgroundLaw_planeTurn β π hg u hgu hz hv) h b
  refine variance_le_of_tilted_ward ρ (H := axisSum z.val h) (A := axisSum v.val h)
    (continuous_axisSum v.val b) (continuous_axisSum z.val b)
    (integral_free_axis_zero μ hiv hiz hvz' ha h b) ?_ ?_ ?_
  · intro s _
    dsimp only
    rw [hρ]
    exact (variance_coordinateTilt_le hij hβ π hg v z h hh b s).trans_eq
      (integral_free_axis_sq μ hiv hiz hvz' hc h b s)
  · intro s _
    dsimp only
    rw [hρ]
    exact (hw s).1
  · intro s _
    dsimp only
    rw [hρ]
    exact (hw s).2

theorem variance_record_le (hij : i ≠ j) (hβ : 0 ≤ β) (π : Site →+ T)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (k h : T → ℝ) (hh : ∀ a, 0 ≤ h a) {F : ℝ → ℝ} (hF : IsRecordResponse F)
    (ω : T → Sparse.Record) {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) (b : T → ℝ) :
    let P := (torusLaw N β π).toMeasure.tilted
      (fun η => axisSum u.val k η + axisSum v.val h η)
    let ρ := P.tilted (fun η => Real.log (Sparse.recordWeight p (fun a => F ((η a).val u.val)) ω))
    variance (axisSum v.val b) ρ ≤ ∫ η, (axisSum z.val b η)^2 ∂ρ := by
  dsimp only
  rw [← posterior_eq_tilted β π u v k h hF ω hp]
  exact variance_signed_le hij hβ π huv huz hvz (admissible_recordSiteWeight u k hF ω)
    (recordSiteWeight_axis u k F ω) h hh b

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
