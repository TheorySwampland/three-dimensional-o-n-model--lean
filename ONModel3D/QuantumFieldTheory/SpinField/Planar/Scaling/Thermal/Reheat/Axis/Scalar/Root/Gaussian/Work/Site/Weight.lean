module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Posterior.Signal

/-! Change physical coordinates in a thermal Stokes report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stokes

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response
open Response.Root (place)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential motion boundary exactWeight report)

variable {β : ℝ} {I : Type} [Fintype I] {ν : Grid.Law} {h : ℝ}

theorem mixed_place (hν : Detect.Row β ν)
    (T : Grid.Table I) (a : Site) (h : ℝ) (o e : Point 2) (Y : I × Fin 2 → ℝ)
    (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    let U := place T a h o e
    Posterior.mixed ν U.signal U.velocity Y n i b =
      h⁻¹ ^ Chain.steps b * Posterior.mixed ν T.signal T.velocity Y n i b := by
  intro U
  have hp : MeasurePreserving (Posterior.shift a).symm ν.toMeasure ν.toMeasure :=
    Detect.Posterior.shift_preserving hν (-a)
  have hs (i j σ) : U.signal (i,j) ((Posterior.shift a).symm σ) = T.signal (i,j) σ := by
    simp only [U, place, Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  have hv (i b j σ) : U.velocity i b j ((Posterior.shift a).symm σ) =
      Chain.cost h⁻¹ b * T.velocity i b j σ := by
    simp only [U, place, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      MeasurableEquiv.apply_symm_apply]
  rw [← Chain.cost_prod]
  exact Posterior.relabel_mixed (f := Equiv.refl I) (τ := (Posterior.shift a).symm)
    (S := T.signal) (R := U.signal) (V := T.velocity) (W := U.velocity)
    (y := Y) (z := Y) (a := Chain.cost h⁻¹) hp hs (fun _ _ => rfl) hv n i b

theorem rooted_place (hν : Detect.Row β ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (Y : I × Fin 2 → ℝ) (A : Potential) (n : ℕ) :
    Chain.rooted (Response.Root.place T a h o e) ν Y (h*M) (motion A) (boundary A) n =
      Response.Root.chain ν M (exactWeight A T h o e) T Y n := by
  classical
  unfold Chain.rooted Response.Root.chain
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_)
  by_cases hi : Grid.Included T M n i
  · rw [ite_eq_left ((Response.Root.included_place T a hh M o e n i).mpr hi),ite_eq_left hi]
    unfold Chain.atTuple
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mixed_place hν T a h o e Y n i b]
    exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
  rw [ite_eq_right (mt (Response.Root.included_place T a hh M o e n i).mp hi),ite_eq_right hi]

theorem report_place (hν : Detect.Row β ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (A : Potential) (p : Probe.Sample I) :
    report ν (Response.Root.place T a h o e) A (h*M) p =
      Response.Root.strain ν M (exactWeight A T h o e) T (Grid.report T (Posterior.shift a p.1) p.2) := by
  let Y := Grid.report T (Posterior.shift a p.1) p.2
  exact congrArg₂ (· + ·) (rooted_place hν T a hh M o e Y A 2)
    (rooted_place hν T a hh M o e Y A 3)

theorem mean_place (hν : Detect.Row β ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (A : Potential) (σ : SpinConfiguration 2) :
    Probe.mean (report ν (Response.Root.place T a h o e) A (h*M)) σ =
      Response.Root.root ν M (exactWeight A T h o e) T (Posterior.shift a σ) :=
  integral_congr_ae (.of_forall fun ξ => report_place hν T a hh M o e A (σ,ξ))

theorem centered_place (hν : Detect.Row β ν)
    (T : Grid.Table I) (a : Site) (hh : 0 < h) (M : ℝ)
    (o e : Point 2) (A : Potential) (σ : SpinConfiguration 2) :
    Grid.centered ν (Probe.mean (report ν (Response.Root.place T a h o e) A (h*M))) σ =
    Grid.centered ν (Response.Root.root ν M (exactWeight A T h o e) T) (Posterior.shift a σ) := by
  simp only [Grid.centered, mean_place hν T a hh]
  exact congrArg (_ - ·) ((Detect.Posterior.shift_preserving hν a).integral_comp' _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stokes
end
