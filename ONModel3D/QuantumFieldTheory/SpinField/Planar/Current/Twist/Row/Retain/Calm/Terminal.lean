module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Shed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Trace.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Stack

/-! Terminal prices and the cost of a large set of sites without sound pads. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain Bridge.Chain.Marks
open Height.Wave (Space)
open Long.Cone.State (Window)
open Qualification (amplitude amplitude_pos)
open Long.Cone.Order (final leg load mass_scale mass_mono measurable_leg)
open Long.Cone.Calm (crowd quota quota_spec quota_power crowd_size size_measurable size_mono)
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ} {ρ p A : ℝ}

/-- Conditions on a terminal weight for all the scales of one panel. -/
structure Terminal (ν : ProbabilityMeasure (SpinConfiguration 2)) (hν : IsFreeBoundaryState betaChi ν)
    (p ρ β γ : ℝ) (m D : ℕ) (C : ℝ) (D' : ℕ) (C' : ℝ) (s₀ : ℕ) (l : List (Space → ℝ)) (φ : Space → ℝ)
    (B : ℝ) (S : Arrival) (v : ℕ) (hq : 0 ≤ S.q) (σ τ : S.I → ℝ≥0∞)
    (I : ℝ≥0∞) (Pool : Set S.I) : Prop where
  pads : ∀ j t s : ℕ, j + t = v → 4 ≤ t → s + 2 ≤ t → s₀ ≤ s → ∃ lam : S.I → ℝ, 0 ≤ lam ∧
    (∀ b, τ b ≠ 0 → Priced ν p (m+2) D C S v Pool b (2^(j+t-s)) j (lam b)) ∧
      (∑ b, τ b * ENNReal.ofReal (lam b)) * inflow S v σ ≤
        ENNReal.ofReal (B * (((2:ℝ)^t)^12 * ((2:ℝ)^v)^3)) * I
  plain : ∀ s : ℕ, s + 2 ≤ v → s₀ ≤ s → ∃ lam : S.I → ℝ, 0 ≤ lam ∧
    (∀ b, τ b ≠ 0 → Paired ν (m+2) D' C' S Pool b (2^(v-s)) (lam b)) ∧
      (∑ b, τ b * ENNReal.ofReal (lam b)) * inflow S v σ ≤
        ENNReal.ofReal (B * (((2:ℝ)^v)^12 * ((2:ℝ)^v)^3)) * I
  load : load S.graph σ (l.map (medium hν v S hq).mark : List (S.I → ℝ≥0∞)) τ S.q ≤
    ENNReal.ofReal B * I
  lag : final S.graph σ (l.map (medium hν v S hq).mark : List (S.I → ℝ≥0∞)) τ
    (fun s => lag ((medium hν v S hq).mark φ) S.q s * lag ((medium hν v S hq).mark φ) S.q s) S.q ≤
      ENNReal.ofReal B * I
  cross : ∀ i u, i + u = v → final S.graph σ
    (l.map (medium hν v S hq).mark : List (S.I → ℝ≥0∞)) τ
      (crossing S S.q (ball S v ρ) (Relative.Probe.base S.o v) i (5+u) m) S.q ≤ ENNReal.ofReal
        (B * (((2:ℝ)^v)^3 * amplitude ν (2^v))^(m+2) * ((2:ℝ)^u)^(-β)) * I
  shed : ∀ i u : ℕ, i + u = v → 4 ≤ u → 2*(2:ℝ)^i < (16-ρ)*2^v → Long.Cone.Order.mass S.graph σ
    (l.map (medium hν v S hq).mark : List (S.I → ℝ≥0∞))
      (fun u r => (medium hν v S hq).size (shed S v i ρ r) * leg S.graph τ u r) S.q ≤
        ENNReal.ofReal (B * ((2:ℝ)^u)^(-γ)) * I


theorem crowd_shed (hν : IsFreeBoundaryState betaChi ν) {γ K : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K)
    {S : Arrival} {v i u t : ℕ} (h : Fit ν p A M S v) (htu : t ≤ u + 1) (htv : t ≤ v) (hγ' : γ ≤ 1)
    {σ τ : S.I → ℝ≥0∞} {J : ℝ≥0∞} {L : List (S.I → ℝ≥0∞)}
    (hs : Long.Cone.Order.mass S.graph σ L (fun u r => (medium hν v S h.ready.nonneg).size (shed S v i ρ r) *
      leg S.graph τ u r) S.q ≤ ENNReal.ofReal (K * ((2:ℝ)^u)^(-γ)) * J)
    {P : (S.I → ℝ) → Set S.I} (hP : ∀ r, 0 ≤ r → r ≤ S.q → P r ⊆ shed S v i ρ r) :
    ENNReal.ofReal (((2:ℝ)^t)^(γ/4)) * Long.Cone.Order.mass S.graph σ L (fun u r =>
      crowd P (quota v (((2:ℝ)^t)^(-(γ/2)))) r * leg S.graph τ u r) S.q ≤
        ENNReal.ofReal (2*K * ((2:ℝ)^t)^(-(γ/4))) * J := by
  have hq := h.ready.nonneg
  let N := medium hν v S hq
  have hT : (0:ℝ) < 2^t := by positivity
  have hT₁ : (1:ℝ) ≤ 2^t := one_le_pow₀ one_le_two
  obtain ⟨hn,-,hn'⟩ := quota_spec (quota_power hγ' htv)
  set n := quota v (((2:ℝ)^t)^(-(γ/2)))
  have e₁ : (((2:ℝ)^t)^(-(γ/2)))⁻¹ = ((2:ℝ)^t)^(γ/2) := by rw [← Real.rpow_neg hT.le,neg_neg]
  rw [e₁] at hn'
  have hm : ∀ w, Measurable fun r => N.size (shed S v i ρ r) * leg S.graph τ w r :=
    fun w => (size_measurable N (shed_seen S v i ρ)).mul (measurable_leg S.graph _ w)
  have h₁ : Long.Cone.Order.mass S.graph σ L (fun u r => crowd P n r * leg S.graph τ u r) S.q ≤
      ENNReal.ofReal (((2:ℝ)^t)^(γ/2)) * Long.Cone.Order.mass S.graph σ L (fun u r => N.size (shed S v i ρ r) *
        leg S.graph τ u r) S.q := by
    rw [← mass_scale S.graph hm]
    refine mass_mono S.graph hq fun w r hr hrq => ?_
    rw [← mul_assoc]
    refine mul_le_mul' ((crowd_size N P hn r).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hn')
      (size_mono N (hP r hr hrq)))) le_rfl
  refine (mul_le_mul' le_rfl (h₁.trans (mul_le_mul' le_rfl hs))).trans ?_
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h₂ : ((2:ℝ)^u)^(-γ) ≤ 2 * ((2:ℝ)^t)^(-γ) := by
    have h₃ : (2:ℝ)^t/2 ≤ 2^u := by
      rw [div_le_iff₀ two_pos,← pow_succ]
      exact pow_le_pow_right₀ one_le_two htu
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₃ (by linarith)).trans ?_
    rw [Real.div_rpow hT.le zero_le_two,div_eq_mul_inv,← Real.rpow_neg zero_le_two,neg_neg,mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (2:ℝ)^γ ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hγ'
      _ = 2 := Real.rpow_one _
  calc _ ≤ ((2:ℝ)^t)^(γ/4) * ((2:ℝ)^t)^(γ/2) * (K * (2 * ((2:ℝ)^t)^(-γ))) := by gcongr
    _ = 2*K * (((2:ℝ)^t)^(γ/4) * ((2:ℝ)^t)^(γ/2) * ((2:ℝ)^t)^(-γ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hT,← Real.rpow_add hT]
      congr 2
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
