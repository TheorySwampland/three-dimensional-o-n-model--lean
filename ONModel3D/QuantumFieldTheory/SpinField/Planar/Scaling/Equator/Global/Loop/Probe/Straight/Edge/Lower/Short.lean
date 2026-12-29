module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Edge.Lower
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! The band length near the disk is small. Integrating the endpoint
singularity now gives three quarters of a power of that length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon
open Window.Pulse

variable {S : Finset Sweep.Site → ℝ} {M q t L A δ C v : ℝ} {n k : ℕ}

def Short (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ k : ℕ, ∃ (C : ℝ) (n₀ : ℕ), 0 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n →
    ∀ L : ℝ, 0 < L → L ≤ 1 →
    ∃ U : ℝ → ℝ → ℝ, Measurable (Function.uncurry U) ∧ (∀ z s, 0 ≤ U z s) ∧
      (∀ t, ∀ z ∈ Ioo 0 L, -flow S n (exp (t+L)) (t+z) ≤ U z (t+z)) ∧
      ∀ t A δ : ℝ, 1 ≤ A → 0 ≤ δ → Leakage.ArmBound S k t L A δ →
        IntegrableOn (fun p : ℝ × ℝ => U p.1 (t+p.1+p.2)) (Ioo 0 L ×ˢ Potential.band k) ∧
        (∫ z in Ioo 0 L, ∫ s in Potential.band k, U z (t+z+s)) ≤
          C * (A * (n:ℝ) ^ (1/4:ℝ) + δ) * L^(3/4:ℝ)

private theorem kernel_short (hL : 0 < L) (hL' : L ≤ 1) (hn : 2 ≤ n) :
    (∫ z in Ioo 0 L, kernel n L z) ≤ 3 * (n:ℝ)^(1/4:ℝ) * L^(3/4:ℝ) := by
  let p : ℝ := -1/4
  have hp : -1 < p := by unfold p; norm_num
  have hi : IntervalIntegrable (fun z => (L-z)^p) volume 0 L := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := L) hp).comp_sub_left L
    simpa only [sub_zero,sub_self] using h.symm
  have hu : IntegrableOn (fun z => (L-z)^p) (Ioo 0 L) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le).mp hi
  have hv : IntegrableOn (fun _ => (1 : ℝ)) (Ioo 0 L) := integrableOn_const measure_Ioo_lt_top.ne
  have he : (∫ z in Ioo 0 L, (L-z)^p) = L^(p+1)/(p+1) := by
    rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_comp_sub_left (fun x => x^p) L,sub_self,sub_zero,
      integral_rpow (.inl hp),zero_rpow (show p + 1 ≠ 0 by linarith), sub_zero]
  unfold kernel
  rw [integral_add hv (hu.const_mul _),integral_const_mul,he,
    setIntegral_const,volume_real_Ioo,sub_zero,max_eq_left hL.le,smul_eq_mul,mul_one]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr := one_le_rpow hn' (by norm_num : (0:ℝ) ≤ 1/4)
  have hu' : p + 1 = 3/4 := by unfold p; norm_num
  rw [hu',← mul_div_assoc]
  have h₁ := mul_le_mul_of_nonneg_right hr (rpow_nonneg hL.le (3/4:ℝ))
  have h₂ : L ≤ L ^ (3/4 : ℝ) := by
    simpa using rpow_le_rpow_of_exponent_ge hL hL' (by norm_num : (3/4:ℝ) ≤ 1)
  linarith only [h₁,h₂,hL]

private theorem integrated_short (hL : 0 < L) (hL' : L ≤ 1) (hn : 2 ≤ n) {A δ B : ℝ}
    (hA : 1 ≤ A) (hδ : 0 ≤ δ) (hB : 0 ≤ B) :
    IntegrableOn (fun z => 8 * (A * kernel n L z + δ) + 8 * (n:ℝ)^(1/4:ℝ) * B) (Ioo 0 L) ∧
      (∫ z in Ioo 0 L, 8 * (A * kernel n L z + δ) + 8 * (n:ℝ)^(1/4:ℝ) * B) ≤
        (24 + 8*B) * (A * (n:ℝ)^(1/4:ℝ) + δ) * L^(3/4:ℝ) := by
  have hi := (kernel_integral hL hn).1
  have hk := kernel_short hL hL' hn
  have hj : IntegrableOn (fun _ => δ) (Ioo 0 L) := integrableOn_const measure_Ioo_lt_top.ne
  have hu : IntegrableOn (fun _ => 8 * (n:ℝ)^(1/4:ℝ) * B) (Ioo 0 L) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hv : IntegrableOn (fun z => 8 * (A * kernel n L z + δ)) (Ioo 0 L) :=
    ((hi.const_mul A).add hj).const_mul (8:ℝ)
  refine ⟨hv.add hu,?_⟩
  rw [integral_add hv hu,integral_const_mul,integral_add (hi.const_mul _) hj,
    integral_const_mul,setIntegral_const,setIntegral_const,
    volume_real_Ioo,sub_zero,max_eq_left hL.le,smul_eq_mul,smul_eq_mul]
  let N := (n:ℝ) ^ (1/4:ℝ)
  have hA' := zero_le_one.trans hA
  have hn' : 0 ≤ N := by unfold N; positivity
  have h₂ : L ≤ L ^ (3/4 : ℝ) := by
    simpa using rpow_le_rpow_of_exponent_ge hL hL' (by norm_num : (3/4:ℝ) ≤ 1)
  have hh : N * B * L ≤ B * (A*N + δ) * L^(3/4:ℝ) := by
    rw [mul_comm N B]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      ((le_mul_of_one_le_left hn' hA).trans (le_add_of_nonneg_right hδ)) hB) h₂ hL.le
      (by positivity)
  have he := mul_le_mul_of_nonneg_left hk hA'
  linarith only [hh,he,mul_le_mul_of_nonneg_left h₂ hδ,mul_nonneg hδ hL.le]

theorem short (hs : StripEntropy S M) (hf : FlipInvariant S)
    (hx : ∀ t, 0 ≤ Tube.reading S t) (hb : Leakage.SlopeBudget S) : Short S := by
  intro k
  obtain ⟨B,hB,hb'⟩ := moment_window hs hf hb k
  refine ⟨24 + 8*B,2,by positivity,fun n hn L hL hL' => ⟨lowerCost S n L,
    lowerCost_measurable hs hf hn L,lowerCost_nonneg hs hf hn L,?_,?_⟩⟩
  · intro t z hz
    exact negative_flow hs hf (hx _) hn (exp_lt_exp.mpr (by linarith only [hz.2]))
      (shortSide_valid hn L z).1 (shortSide_le hn hz.2 t)
  intro t A δ hA hδ ha
  obtain ⟨hi,hh⟩ := integrated_short hL hL' hn hA hδ hB
  have hj (z : ℝ) : IntegrableOn (fun s => lowerCost S n L z (t+z+s)) (Potential.band k) :=
    ((arm_integrable hs (shortSide_valid hn L z).1 (t+z) k).const_mul _).add
      ((bounded_integrable hs (moment_measurable hs hf) (moment_bound hs hf) (t+z) k).const_mul _)
  obtain ⟨hu,hg⟩ := product (lowerCost_measurable hs hf hn L)
    (lowerCost_nonneg hs hf hn L) hj hi (fun _ hz => lowerCost_le hs hf hn hA hb' ha hz)
  exact ⟨hu,hg.trans hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Edge
end
