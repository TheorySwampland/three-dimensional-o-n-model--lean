module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Level

/-! Repeatedly apply the moment comparison at its chosen scale
ratio. Its adjustable coefficient gives an exponent strictly
larger than the growth exponent of the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open NonGaussian (betaChi)
open Detect (Row gibbsAverage freeCube prediction)
open Truncate (Strong high high_pow high_nonneg)
open Heated.Insertion (Base centered centered_bound centered_depends centered_continuous)
open scoped Topology

open Stress.Fixed.Shell (mirror)

variable {u : ℕ → ℕ} {β : ℕ → ℝ} {μ : ℕ → Collision.State}
    {X : ℕ → Observable} {l : ℕ → Observable → ℝ} {γ d a : ℝ}


private theorem choose_rate (hγ : γ ≤ 95/32) (hd : γ < d) {K : ℝ} (hK : 1 ≤ K) :
    ∃ a : ℝ, γ < a ∧ a < d ∧ K^a * (1/4 * K^(-(95/32:ℝ))) ≤ 1/2 := by
  have hp := zero_lt_one.trans_le hK
  have he : K^γ * (1/4 * K^(-(95/32:ℝ))) < 1/2 := by
    have hm := Real.rpow_le_one_of_one_le_of_nonpos hK
      (show γ + -(95/32:ℝ) ≤ 0 by linarith only [hγ])
    rw [Real.rpow_add hp] at hm
    linarith only [hm]
  have ht : ContinuousAt (fun t : ℝ => K^t * (1/4 * K^(-(95/32:ℝ)))) γ := by fun_prop
  have hr : ∀ᶠ t in 𝓝[>] γ, γ < t := self_mem_nhdsWithin
  exact (hr.and (((eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds).and
    (ht.continuousWithinAt.eventually_le_const he))).exists

private theorem step_high {K k M C A δ x y z : ℝ}
    (hK : 0 < K) (hk : 0 < k) (hM : 0 < M) (hδ : 0 < δ) (he : K^a * δ ≤ 1/2)
    (h : 0 ≤ A) (hA : 2*K^a*M*C ≤ A) (hx : k^a * x ≤ C) (hy : k^a * y ≤ A)
    (hz : z ≤ M*x + δ*y) : (K*k)^a * z ≤ A := by
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ K^a*M)
  have h₂ := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ K^a*δ)
  have h₃ := mul_le_mul_of_nonneg_right he h
  rw [Real.mul_rpow hK.le hk.le]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ K^a*k^a)).trans
    (by linarith only [h₁,h₂,h₃,hA])

theorem Level.transport (m : Level u β μ) (hX : Initial u β X) (hγ : γ ≤ 95/32)
    (hd : 0 ≤ d) (hγd : γ < d) (hm : Decay u μ X d) :
    ∃ a : ℝ, γ < a ∧ ∃ K : ℕ, 16 ≤ K ∧ ∃ A > (0:ℝ), ∀ j : ℕ, ∀ᶠ i in atTop,
      let k := K^j * 4
      (k:ℝ)^a * high (β i) 128 (X i) (k*u i) ≤ A := by
  obtain ⟨H,hH,hh⟩ := hX.localize
  obtain ⟨C,hC,hc⟩ := m.first hX hd hm
  obtain ⟨b,K,M,_,hK,hM,h⟩ := Truncate.estimate (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨b₀,E,hE,hn⟩ := high_nested
  have hK' : (1:ℝ) ≤ K := Nat.one_le_cast.mpr (by omega)
  have hK₀ := zero_lt_one.trans_le hK'
  obtain ⟨a,ha,ha',hr⟩ := choose_rate hγ hγd hK'
  let A := max (2*(K:ℝ)^a*M*C) (4^a*(E*H))
  have hA : 0 < A := lt_max_of_lt_left (by positivity)
  refine ⟨a,ha,K,hK,A,hA,fun j => ?_⟩
  induction j with
  | zero =>
    simp only [pow_zero,one_mul,Nat.cast_ofNat]
    filter_upwards [hh,m.rows,m.late.eventually_ge_atTop b₀] with i hi hμ hi'
    have hh' := hn _ _ hμ (2*u i) (4*u i) (by omega) (by omega) _
      (by decide : 0 < 128) _ (hX.cont i) hi.1
    exact (mul_le_mul_of_nonneg_left (hh'.trans (mul_le_mul_of_nonneg_left hi.2 hE.le))
      (by positivity : 0 ≤ (4:ℝ)^a)).trans (le_max_right ..)
  | succ j ih =>
    let k := K^j * 4
    have hk : 4 ≤ k := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    have hk' : (1:ℝ) ≤ k := Nat.one_le_cast.mpr (by omega)
    have hk₀ := zero_lt_one.trans_le hk'
    filter_upwards [hh,m.rows,m.late.eventually_ge_atTop b,hc k hk,ih] with i hi hμ hi' ht hy
    have h₂ : 2*u i ≤ k*u i := Nat.mul_le_mul_right _ (by omega)
    have h₃ := h _ _ hμ (k*u i) (by omega) _ (hX.cont i)
      (hi.1.mono (Finset.coe_subset.mpr (Cut.box_subset h₂)))
    have hx := (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hk' ha'.le)
      (Detect.prediction_nonneg _ _)).trans ht
    have hs := step_high hK₀ hk₀ hM (by positivity) hr hA.le
      (le_max_left _ (4^a*(E*H))) hx hy h₃
    dsimp only
    rw [pow_succ' K j,mul_assoc,Nat.cast_mul,mul_assoc]
    exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground
end
