module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CoordinateTilt

/-! The same-site variance comparison in os/vector/shear.md, lines 7–31.
The homogeneous background and the single-site tilt have arbitrary real
strengths. Only the probe in the variance comparison needs nonnegative weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open MeasureTheory ProbabilityTheory
open Critical.Charge (Residual)
open Critical.Activation (admissible_homogeneous avg_homogeneous fieldLaw)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {T : Type} [AddCommGroup T] [Fintype T]

theorem backgroundLaw_homogeneous (β : ℝ) (π : Site →+ T) (u : Residual i j) (H : ℝ) :
    backgroundLaw β π (admissible_homogeneous T u H) = fieldLaw β π u.val H := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_backgroundLaw]
  exact avg_homogeneous β π u H F

theorem variance_shear_tilt_le {u v : Residual i j} (hij : i ≠ j) (hβ : 0 ≤ β)
    (π : Site →+ T) (H : ℝ) (_huv : u ≠ v) (a b : T) (s : ℝ) :
    let ρ := (fieldLaw β π u.val H).toMeasure.tilted (fun η => s * (η b).val v.val)
    variance (fun η => (η a).val v.val) ρ ≤ ∫ η, ((η a).val i)^2 ∂ρ := by
  classical
  let e (y x : T) : ℝ := if x = y then 1 else 0
  have he (x : T) : 0 ≤ e a x := by unfold e; split <;> simp
  have h := variance_tilted_background_le hij hβ π (admissible_homogeneous T u H)
    (EuclideanSpace.single v 1) (by simp [EuclideanSpace.single, PiLp.norm_single]) (e a) he (e b) s
  simpa only [backgroundLaw_homogeneous, probe_single, e, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using! h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
