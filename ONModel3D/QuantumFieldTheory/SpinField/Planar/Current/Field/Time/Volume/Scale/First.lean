module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Pay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Tuple

/-! The first layer of the stopped volume estimate. An arbitrary
weighted sample whose short axial dipoles survive is paid in the
units of the middle radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale

open MeasureTheory NonGaussian
open Threshold (free_at_chi)
open Twist.Row.Retain (Arrival)
open Twist.Row.Region.Suffix (relative)
open Twist.Row.Region.Interval (quotient)
open Scaling.Thermal.Length (X)
open Bridge.Chain.Adaptive (axisStep)

variable {p ρ C₀ A F : ℝ} {N : ℕ}

theorem first (hp : 1 < p) (hp' : p < 2) (hρ : 4-p < ρ) (hr : ρ < 3)
    (hC : 0 < C₀) (hA : 1 ≤ A) (hF : 1 ≤ F) (hN : 18 ≤ N) :
    ∃ Z > (0:ℝ), ∃ t₀ : ℕ, ∀ i j k : ℕ, i ≤ j → j ≤ k → t₀ ≤ k-j →
      Charge.Regular (X betaChi) p C₀ (2^i) →
      Charge.Regular (X betaChi) p C₀ (2^j) →
      Charge.Regular (X betaChi) p C₀ (2^k) →
      relative i ≤ C₀ * relative j →
      ∀ {S : Arrival}, Ready S ρ A F N k →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I} {q : Ω → S.I → ℝ},
      Dominated S.graph S.q S.a μ a q → ∀ d : Ω → Site → ℝ,
      (∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ d ω x ∧ d ω x ≤ 1) →
      (∀ᵐ ω ∂μ, ∑ x ∈ window k, d ω x ≤ (2:ℝ)^k/2^j * ((2:ℝ)^j)^3) →
      (∀ᵐ ω ∂μ, Pads model S k i (window k) (q ω) (d ω) (fun x => x + axisStep i)) →
      Paid μ (fun ω => future S.graph (window k) S.P (a ω) (q ω) (d ω))
        (Z * ((2:ℝ)^k/2^j)^Volume.power * Volume.unit (2^j) * S.row k) := by
  have hρ' : 0 ≤ ρ := by linarith only [hp',hρ]
  obtain ⟨B,C,e,hB,hC',he,ht⟩ := Twist.Row.Retain.Calm.priced_local
    free_at_chi hρ' hr (39+2) ⟨20,rfl⟩
  obtain ⟨u,t₀,h₀,hw⟩ := placement B 39
  obtain ⟨L,hL,hl⟩ := close hp hp' hρ hr hC N hN u
  obtain ⟨J,hJ,hj⟩ := far_cost hp hp' hρ hr hC (le_refl 39) hC' he
  have hR := div_pos (mul_pos (zero_lt_one.trans_le hF) (sq_pos_of_pos (zero_lt_one.trans_le hA))) hC'
  have hT := tariff_pos 39 (zero_le_one.trans hF) hL.le
    (mul_nonneg (feeConstant_pos 39 hR.le).le hJ.le)
  refine ⟨_,hT,t₀,?_⟩
  intro i j k hij hjk hgap hi hmid hk hrel S hs Ω _ μ a q ha d hd hsum hpads
  obtain ⟨hm,hb,hsmall,hb'⟩ := hw i j k hij hgap
  have hnear := hl j k hjk hmid hb
  rw [← quotient hjk,mul_assoc L] at hnear
  have hfar := hj i j k hij hjk (h₀.trans hgap) hi hmid hk hrel
  have hu := Volume.unit_pos (t := 2^j) (one_le_pow₀ one_le_two)
  rw [mul_assoc (tariff ..)]
  exact hs.pay (hij.trans hjk) hb hB (one_le_pow₀ one_le_two) hb' hC' he.le
    (by positivity) (quota_bound hjk) (by positivity) le_rfl hnear hfar
    (fun z hz => ht hs.indexed hs.upper hs.compare hm z hz _ _ hsmall) ha hd hsum hpads

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Scale
