module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Taylor.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Rapid

/-! On the dyadic cutoff of radius R, use curvatures up to R⁻⁸⁰.
The compact cubic error and the screened exterior are then both
bounded by a constant times R⁻¹⁶¹. Polynomial interpolation gives
the physical two-term expansion at zero curvature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier

open Critical Critical.Interaction NonGaussian MeasureTheory Filter Set
open Collision (Window)
open Probe (transverse valued measured)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {u : ℕ → ℕ} {p : RealTest} {Q : FieldLaw 2} {δ ε Δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : Uniqueness.Realizes ν S p u Q) (hs : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)

private theorem dyadic_range {R s : ℝ} (hR : 1 ≤ R) (hs : 0 < s) (h : s ≤ (R⁻¹)^80) :
    s ∈ Ioc (0:ℝ) 1 ∧ s*R^2 ≤ 1 ∧ R^72*s^3 ≤ (R⁻¹)^161 := by
  have hr := zero_lt_one.trans_le hR
  have hu : s ≤ 1 := h.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR))
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity)] at h
  refine ⟨⟨hs,hu⟩,(mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide : (2:ℕ) ≤ 80)) hs.le).trans h,?_⟩
  rw [inv_pow,← one_div,le_div_iff₀ (by positivity)]
  calc
    _ = s^3 * R^(72+161) := by rw [pow_add,mul_comm (R^72) (s^3),mul_assoc]
    _ ≤ s^3 * R^(80*3) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (by decide)) (by positivity)
    _ = (s * R^80)^3 := by rw [mul_pow,← pow_mul]
    _ ≤ 1 := pow_le_one₀ (by positivity) h

include hν hS hp h hs hc

theorem expansion :
    let hu := (calibrate hν hS hp h.cluster hs).2.1
    ∃ a b C : ℝ, 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ ht : s ∈ Ioc (0:ℝ) 1,
      |Probe.response hu ht - (a+b*s)| ≤ C*s^2 := by
  intro hu
  obtain ⟨A,hA,h₁⟩ := response_rapid hν hS hp h hs hc 161
  obtain ⟨B,hB,h₂⟩ := Taylor.compact hν hS hp h.cluster hs
  obtain ⟨M,hM,h₃⟩ := Taylor.flatMass_upper
  let F (s : ℝ) := if ht : s ∈ Ioc (0:ℝ) 1 then Probe.response hu ht * flatMass s else 0
  have hk : 0 < A*M+B := by positivity
  have he : ∀ᶠ n : ℕ in atTop, ∃ a b c : ℝ, ∀ s : ℝ, 0 < s →
      s ≤ ((1/2:ℝ)^n)^80 → |F s-(a+b*s+c*s^2)| ≤ (A*M+B)*((1/2:ℝ)^n)^161 := by
    have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
    filter_upwards [ht.eventually h₁,ht.eventually_ge_atTop 1] with n hn hr
    let R := (2:ℝ)^n
    have hR : 0 < R := zero_lt_one.trans_le hr
    obtain ⟨a,b,c,h₄⟩ := h₂ hR hr
    refine ⟨a,b,c,?_⟩
    intro s h₀ hx
    rw [one_div,inv_pow] at hx ⊢
    obtain ⟨hts,hsmall,hpow⟩ := dyadic_range hr h₀ hx
    have hy := hn hts hR hsmall
    have hm := flatMass_pos (s := s) ⟨h₀.le,hts.2⟩
    have hz := mul_le_mul hy.2 (h₃ s ⟨h₀.le,hts.2⟩) hm.le (by positivity)
    have hv' := mul_le_mul_of_nonneg_left hpow hB.le
    rw [← mul_assoc] at hv'
    have hv := (h₄ hts).trans hv'
    dsimp only [F]
    rw [dite_eq_left hts,add_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add ?_ hv)
    rw [← sub_mul,abs_mul,abs_of_nonneg hy.1,abs_of_pos hm]
    exact hz.trans_eq (by rw [div_eq_mul_inv,mul_right_comm,inv_pow])
  obtain ⟨a,b,C,hC,hf⟩ := Taylor.interpolation hk he
  obtain ⟨x,z,D,hD,hg⟩ := Taylor.divide a b hC
  refine ⟨x,z,D,hD,?_⟩
  filter_upwards [hf] with s hs' ht
  dsimp only [F] at hs'
  rw [dite_eq_left ht] at hs'
  exact hg ⟨ht.1.le,ht.2⟩ hs'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier
