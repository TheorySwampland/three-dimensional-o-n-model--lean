module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Axial.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Ward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the signed pointwise estimate to the physical Ward
calibration. The hole radius is fixed before taking the sample
limit and is sent to zero only afterwards. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial

open NonGaussian MeasureTheory Real Filter Set
open Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Reference (Test signed Ward)
open Rigid.Special.Source.Reference renaming site → axialSite, mass → weightNorm
open scoped Topology

variable {j : ℝ → ℝ} {F : Frame} {t s L h K B : ℝ} {ν : State}

theorem signed_estimate (hj : Test j)
    (hp : ∀ v, |v| ≤ 1 →
      |F.traceError L h (F.tracePoint s v) + slope F.ν (width (F.t+s-v))/2| ≤ K) :
    |signed F j L h s + (∫ v, j v * slope F.ν (width (F.t+s-v))) / 2| ≤
      weightNorm j * K := by
  have hi : Integrable (fun v => j v * F.traceError L h (F.tracePoint s v)) :=
    hj.sample (F.t+s) (fun k => F.traceError L h (axialSite k))
  have hg : Integrable (fun v => j v * slope F.ν (width (F.t+s-v)) / 2) :=
    (hj.sample (F.t+s) (slope F.ν)).div_const _
  change |(∫ v, j v * F.traceError L h (F.tracePoint s v)) + _| ≤ _
  rw [← integral_div,← integral_add hi hg,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hj.integrable.abs.mul_const K) ?_).trans_eq
    (by rw [integral_mul_const];rfl)
  filter_upwards with v
  rw [Real.norm_eq_abs,mul_div_assoc,← mul_add,abs_mul]
  rcases le_or_gt |v| 1 with hv|hv
  · exact mul_le_mul_of_nonneg_left (hp v hv) (abs_nonneg _)
  simp [hj.support _ hv]

theorem signed_uniform (hj : Test j) (hν : IsFreeBoundaryState betaChi ν) (B : ℝ) :
    ∃ C > (0:ℝ), ∀ {F : Frame} {s h L K : ℝ}, F.ν = ν → B+4 ≤ F.t → |s| ≤ B →
      (∀ v, |v| ≤ 1 →
        |F.traceError L h (F.tracePoint s v) + slope F.ν (width (F.t+s-v))/2| ≤ K) →
      |signed F j L h s + smooth F.ν (deriv j) (F.t+s)/2| ≤
        weightNorm j * K + C * exp (-F.t) := by
  obtain ⟨C,hC,hg⟩ := averaged_slope hj hν
  refine ⟨C * exp (2+B) / 2,by positivity,?_⟩
  intro F s h L K hF ht hs hp
  have hw : 3 ≤ width (F.t+s-2) := by
    apply Nat.cast_le (α := ℝ) |>.mp
    refine le_trans ?_ (Nat.le_ceil _)
    push_cast
    linarith only [ht,(abs_le.mp hs).1,Real.add_one_le_exp (F.t+s-2)]
  have ha := signed_estimate hj hp
  have hb := hg _ hw
  rw [← hF] at hb
  have hc := hb.trans (mul_le_mul_of_nonneg_left
    (show exp (2-(F.t+s)) ≤ exp (2+B) * exp (-F.t) by
      rw [← exp_add,exp_le_exp]
      linarith only [(abs_le.mp hs).1]) hC.le)
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1,(abs_le.mp hc).1],
    by linarith only [(abs_le.mp ha).2,(abs_le.mp hc).2]⟩

variable {u : Ultrafilter ℕ} {X : ℕ → Frame} {R a e : ℕ → ℝ} {σ : ℝ}

theorem ward (hν : IsFreeBoundaryState betaChi ν) (hF : ∀ i, (X i).ν = ν)
    (ht : Tendsto (fun i => (X i).t) u atTop)
    (ha : ∀ i, 0 < a i) (hσ : 0 < σ)
    (hl : Tendsto (fun i => exp (-(X i).t) / a i) u (𝓝 0))
    (he : Tendsto (fun i => e i / a i) u (𝓝 0))
    (hp : ∀ B > (0:ℝ), ∃ K : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ᶠ i in u,
      ∀ s, |s| ≤ B → ∀ v, |v| ≤ 1 →
      |(X i).traceError (R i) h ((X i).tracePoint s v) +
        slope (X i).ν (width ((X i).t+s-v))/2| ≤ K * (a i*h^σ + e i)) :
    Ward u X R a := by
  intro j hj B hB ε hε
  obtain ⟨C,_,hc⟩ := signed_uniform hj hν B
  obtain ⟨K,hk⟩ := hp B hB
  have hd : Tendsto (fun h : ℝ => weightNorm j * K * h^σ) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [Real.zero_rpow hσ.ne',mul_zero] using
      (h₀.rpow_const (Or.inr hσ.le)).const_mul (weightNorm j * K)
  filter_upwards [hk,hd.eventually_lt_const (half_pos hε)] with h hg hh
  have hm := (he.const_mul (weightNorm j * K)).add (hl.const_mul C)
  rw [mul_zero,mul_zero,add_zero] at hm
  filter_upwards [hg,ht.eventually_ge_atTop (B+4),hm.eventually_le_const (half_pos hε)]
    with i hi ht' hr s hs
  refine (hc (hF i) ht' hs (hi s hs)).trans ?_
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_le_iff₀ (ha i)] at hr
  linarith only [hr,mul_le_mul_of_nonneg_right hh.le (ha i).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial
