module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Remote
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate a magnetic quotient directly in the wall's spin unit.
Both orientations of the same reference pair have a common price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed Set
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Observation.Estimate.Single (spin spin_local)
open Window.Ramp.Budget.Plan.Scale (leg leg_pos)

variable {F : Frame} {w : Site} {X : Observable} {D J b U : ℝ} {n : ℕ}

structure Reference (F : Frame) (w : Site) (n : ℕ) (J : ℝ) : Prop where
  large : 2 ≤ n
  apart : 10 * ((n:ℝ) + n) < ‖w‖
  positive : 0 < ∫ σ, traceWord w σ ∂F.ν.toMeasure
  price : leg F.ν n ^ 2 ≤ J * ∫ σ, traceWord w σ ∂F.ν.toMeasure

theorem Reference.neg (h : F.Reference w n J) (hν : IsFreeBoundaryState betaChi F.ν) :
    F.Reference (-w) n J := by
  have he := Construction.Displacement.shift_mean hν (traceWord_bound (-w)).1 w
  rw [traceWord_shift] at he
  exact ⟨h.large,by rw [norm_neg]; exact h.apart,he ▸ h.positive,by rw [← he]; exact h.price⟩

theorem traceRatio_sub (h : F.Reference w n J) (hx : IsBoundedObservable X) (b : ℝ) :
    F.traceRatio w X - b = Gap.pairing F.ν (Count.mark X 0 - b • spin 0)
      (shift w (spin 0)) / (∫ σ, traceWord w σ ∂F.ν.toMeasure) := by
  have hw := traceWord_bound w
  have he (σ) : (Count.mark X 0 - b • spin 0) σ * shift w (spin 0) σ =
      (X * traceWord w) σ - b * traceWord w σ := by
    simp only [Count.mark,traceWord,Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,sub_mul,mul_assoc]
  simp only [Gap.pairing,he]
  have hi : Integrable (X * traceWord w) F.ν.toMeasure := (hx.mul hw).integrable F.ν
  rw [integral_sub hi ((hw.integrable F.ν).const_mul b),
    integral_const_mul,sub_div,mul_div_cancel_right₀ _ h.positive.ne']
  rfl

theorem Reference.bound (h : F.Reference w n J) (E : Count.Estimate F.ν)
    (hc : Gap.Compact.ProductControl F.ν D) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box n : Set Site))
    (hu : prediction (Count.mark X 0 - b • spin 0) n ≤ U * leg F.ν n) :
    |F.traceRatio w X - b| ≤ D^2 * E.B * J * U := by
  have hi : IsBoundedObservable (spin 0) := coordinate_bounded 0 0
  have ht := (spin_local n).support 0
  have hp := Gap.Infinity.two_box hc h.large h.apart
    ((Count.mark_bound hx 0).sub (hi.smul b)) hi
    (fun _ _ e => congrArg₂ (· - ·) (Count.mark_support hs 0 e) (congrArg (b • ·) (ht e)))
    ht hu (E.predict n (by have := h.large; omega) 0)
  have hU := nonneg_of_mul_nonneg_left ((prediction_nonneg ..).trans hu) (leg_pos E.test.free n)
  have hB := E.positive
  rw [traceRatio_sub h hx,abs_div,abs_of_pos h.positive,div_le_iff₀ h.positive]
  refine hp.trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left h.price (show 0 ≤ D^2 * E.B * U by positivity)).trans_eq
      (by ring)))
  exact le_of_eq (by ring)

theorem Reference.flux (h : F.Reference w n J) (E : Count.Estimate F.ν)
    (hc : Gap.Compact.ProductControl F.ν D) {l : ℕ} {u : ℝ}
    (hf : Count.Local F.ν E.α l (F.flux u) U) (hn : l ≤ n) :
    |F.traceRatio w (F.flux u) - F.count u| ≤
      D^2 * E.B * J * (U * Selection.Observation.Estimate.Single.gain E.α l n) :=
  h.bound E hc hf.scalar.bounded
    (hf.support.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hn)))
    ((hf.outer n hn 0).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
