module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Maximum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Band
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A monotone positive-frequency divergence density has the required power
majorant as soon as its dilated heat readings are bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter Set MeasureTheory Real Critical Collision NonGaussian Orbit
open Poisson (target)
open scoped ENNReal Topology

/-- Bounded dilated heat readings give eighth-order control of the low-energy mass. -/
theorem mass_cap {σ : Measure ℝ} {B : ℝ}
    (hi : ∀ r > (0:ℝ), Integrable (fun x => exp (-(r*x))) σ)
    (hB : ∀ s, target 8 1 σ s ≤ B) {x : ℝ} (hx : 0 < x) :
    σ (Iio (2*x)) ≤ ENNReal.ofReal (exp 1 * (B * (4*x)^8)) := by
  have htime : 0 < (4*x)⁻¹ := by positivity
  have hexp : exp (8*log ((4*x)⁻¹)) = ((4*x)⁻¹)^8 := calc
    _ = (exp (log ((4*x)⁻¹)))^8 := exp_natCast_mul 8 _
    _ = _ := by rw [exp_log htime]
  have hscale : 2 * 1 * exp (log ((4*x)⁻¹)) = (2*x)⁻¹ := by
    rw [exp_log htime]
    field_simp; ring
  have he := hB (log ((4*x)⁻¹))
  rw [target,hexp,hscale] at he
  change ((4*x)⁻¹)^8 * laplace σ ((2*x)⁻¹) ≤ B at he
  rw [inv_pow,inv_mul_eq_div] at he
  have hL := (div_le_iff₀ (by positivity : 0 < (4*x)^8)).mp he
  exact (mass_below (m := σ) (by positivity : 0 < 2*x) (hi _ (by positivity))).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hL (exp_pos 1).le))

/-- The heat bound alone rules out zero-energy mass, before any density identification. -/
theorem no_zero_atom {σ : Measure ℝ} {B : ℝ}
    (hi : ∀ r > (0:ℝ), Integrable (fun x => exp (-(r*x))) σ)
    (hB : ∀ s, target 8 1 σ s ≤ B) : σ {0} = 0 := by
  have hc : Continuous (fun x : ℝ => exp 1 * (B * (4*x)^8)) := by fun_prop
  have hlim : Tendsto (fun x : ℝ => ENNReal.ofReal (exp 1 * (B * (4*x)^8)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using ((ENNReal.continuous_ofReal.comp hc).continuousWithinAt
      (s := Ioi (0:ℝ)) (x := 0)).tendsto
  refine le_antisymm ?_ bot_le
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  refine (measure_mono ?_).trans (mass_cap hi hB (mem_Ioi.mp hx))
  intro y hy
  rw [mem_singleton_iff.mp hy]
  exact mul_pos two_pos (mem_Ioi.mp hx)

/-- Integrating the density from x to 2x bounds its value at x by a heat reading. -/
theorem density_cap {σ : Measure ℝ} {m : ℝ → ℝ≥0∞} {B : ℝ}
    (hσ : σ = (volume.restrict (Ioi (0:ℝ))).withDensity m)
    (hm : MonotoneOn m (Ioi 0))
    (hi : ∀ r > (0:ℝ), Integrable (fun x => exp (-(r*x))) σ)
    (hB : ∀ s, target 8 1 σ s ≤ B) :
    σ ≤ ENNReal.ofReal (exp 1 * B * (4:ℝ)^8) • Spectral.weight 8 := by
  let C := exp 1 * B * (4:ℝ)^8
  rw [Spectral.weight,← withDensity_smul _ (Spectral.measurable_power 8),hσ]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := hx
  have hband : Ioo x (2*x) ⊆ Ioi (0:ℝ) := fun _ hy => hx'.trans hy.1
  have hmeasure : ENNReal.ofReal x * m x ≤ σ (Iio (2*x)) := calc
    _ = ∫⁻ _ in Ioo x (2*x), m x := by
      rw [setLIntegral_const, volume_Ioo, show 2*x-x = x by ring, mul_comm]
    _ ≤ σ (Ioo x (2*x)) := by
      rw [hσ,withDensity_apply _ measurableSet_Ioo,Measure.restrict_restrict_of_subset hband]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
      exact hm hx (hband hy) hy.1.le
    _ ≤ σ (Iio (2*x)) := measure_mono fun _ hy => hy.2
  have hmul : ENNReal.ofReal x * m x ≤ ENNReal.ofReal x * ENNReal.ofReal (C * x^7) := by
    refine hmeasure.trans ((mass_cap hi hB hx').trans_eq ?_)
    rw [← ENNReal.ofReal_mul hx'.le]
    congr 1
    unfold C
    ring
  have hd := mul_le_mul_right hmul (ENNReal.ofReal x)⁻¹
  rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hx').ne'
    ENNReal.ofReal_ne_top,one_mul,one_mul] at hd
  change m x ≤ ENNReal.ofReal C * ENNReal.ofReal (x^((8:ℝ)-1))
  rw [show (8:ℝ)-1 = (7:ℕ) by norm_num,rpow_natCast,
    ← ENNReal.ofReal_mul' (by positivity : 0 ≤ x^(7:ℕ))]
  exact hd

/-- Continuity of the actual reading on the magnetic cluster set supplies the
heat bound. A positive axial density and its physical windows then suffice. -/
theorem divergence_of_density {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {R : FieldLaw 2 → ℝ} {σ : Measure ℝ} {m : ℝ → ℝ≥0∞}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {N : ℝ → Network E} {Y : ℝ → (ℝ → ℝ) → E}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hR : ContinuousOn R (clusterLaws ν S p))
    (hσ : σ = (volume.restrict (Ioi (0:ℝ))).withDensity m)
    (hm : MonotoneOn m (Ioi 0))
    (hi : ∀ r > (0:ℝ), Integrable (fun x => exp (-(r*x))) σ)
    (hr : ∀ v, R (timeAct p v Q) = target 8 1 σ v) (hY : Windows σ N Y) :
    Nonempty (Divergence R p Q N) := by
  obtain ⟨B,_,hmax⟩ :=
    (clusterLaws_compact hν hS hp).exists_isMaxOn ⟨Q,hQ⟩ hR
  have hupper (s : ℝ) : target 8 1 σ s ≤ R B := by
    rw [← hr]
    exact hmax (Orbit.timeAct_mem hν hS hp hQ s)
  exact ⟨⟨σ,Y,⟨_,density_cap hσ hm hi hupper⟩,hr,hY⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
