module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Polar.Layer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Form the first moment before estimating the common masked
reading. The residual error may be bounded in absolute value. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Price (Paid)
open Rigid.Special.Source.Insertion (mean_sub mean_smul mass_pos)

open MeasureTheory

variable {F : Frame} {B d r J : ℝ} {w : Site → ℝ} {f : Point 2 → ℝ}

theorem mean_sum (hw : IsBoundedObservable (F.weight f)) {X : Site → Observable}
    (hx : ∀ z, IsBoundedObservable (X z)) (s : Finset Site) :
    F.mean f (∑ z ∈ s, X z) = ∑ z ∈ s, F.mean f (X z) := by
  simp only [mean,Gap.Pressure.tilted,Finset.sum_apply,Finset.sum_mul]
  rw [integral_finsetSum _ (fun z _ => ((hx z).mul hw).integrable F.ν),Finset.sum_div]

theorem mean_vectorLayer (hρ : 0 < F.ρ) (hf : PositiveSource f B)
    (hx : IsBoundedObservable F.A) (d : ℝ) (w : Site → ℝ) (n : ℕ) (i : Fin 3) :
    F.mean f (F.mask d 0 f (F.vectorLayer n w i)) =
      ∑ z ∈ Count.annulus n, F.ringMoment w i z * F.mean f (F.mask d 0 f (F.interaction z)) := by
  have hg := hf.removed F d 0
  have hk := covered_weight hρ (f := -F.removed d 0 f)
    ⟨hg.integrable.neg,hg.compact.neg⟩
  rw [vectorLayer_sum,mask,Finset.sum_mul]
  have hb (z : Site) : IsBoundedObservable
      (F.ringMoment w i z • F.interaction z * F.weight (-F.removed d 0 f)) :=
    (((hx.translate z).mul hx).smul _).mul hk
  rw [mean_sum (covered_weight hρ hf.toCompactSource)
    hb]
  simp only [smul_mul_assoc,mean_smul,mask,interaction]

theorem Radial.approximation (h : F.Radial r w) (hr : 0 < r) (hu : 128 ≤ r*exp F.t)
    (hρ : 0 < F.ρ) (hf : PositiveSource f B) (hx : IsBoundedObservable F.A)
    (hJ : 0 ≤ J) {G : Site → ℝ}
    (hj : ∀ z, ‖F.position z‖ ∈ Icc r (2*r) →
      |G z - F.mean f (F.mask d 0 f (F.interaction z))| ≤ J) (i : Fin 3) :
    let n := Count.inner (exp F.t) r
    |(∑ z ∈ Count.annulus n, F.ringMoment w i z * G z) -
      F.mean f (F.mask d 0 f (F.vectorLayer n w i))| ≤ 2*Count.volumeCost*r^4*J := by
  intro n
  rw [mean_vectorLayer hρ hf hx,← Finset.sum_sub_distrib]
  have hb (z : Site) :
      |F.ringMoment w i z * G z - F.ringMoment w i z * F.mean f (F.mask d 0 f (F.interaction z))| ≤
        2*r * ((exp F.t)^3)⁻¹ * J := by
    by_cases hz : w z = 0
    · simp only [ringMoment,hz,zero_mul,sub_zero,abs_zero]
      positivity
    rw [← mul_sub,abs_mul]
    exact mul_le_mul (h.moment_le hr i z) (hj z (h.support z hz)) (abs_nonneg _) (by positivity)
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun z _ => hb z)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ = ((Count.annulus n).card:ℝ) * ((exp F.t)^3)⁻¹ * (2*r*J) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (Count.annulus_volume (exp_pos _) hu)
      (by positivity : 0 ≤ 2*r*J)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
