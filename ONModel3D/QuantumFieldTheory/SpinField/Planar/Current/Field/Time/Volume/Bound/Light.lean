module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Pay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Plain

/-! Under the quota every retained weight is charged at a common
decaying rate. The direct pair estimate supplies the final layer
where no further rejection is allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Bridge.Chain.Adaptive (axisStep)
open Long.Cone.Calm (Tuned)
open Twist.Row.Retain.Calm (priced_local paired_local)
open Threshold (free_at_chi)


namespace Rate

variable {ρ A F γ α κ : ℝ} {N T m : ℕ}

theorem light (hA : 1 ≤ A) (hF : 1 ≤ F) (hρ : 0 ≤ ρ) (hr : ρ < 3)
    (hN : 1 ≤ N) (hg : 3/(N:ℝ) < 3-ρ)
    (hγ : 0 < γ) (ht : Tuned (3-ρ-3/(N:ℝ)) γ T m α κ) :
    ∃ C > (0:ℝ), ∃ t₀ : ℕ, ∀ k : ℕ, ∀ {S : Arrival}, Ready S ρ A F N k →
      ∀ i t : ℕ, i+t = k → t₀ ≤ t →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ},
      Dominated S.graph S.q S.a μ a p → ∀ d : Ω → Site → ℝ,
      (∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ d ω x ∧ d ω x ≤ 1) →
      (∀ᵐ ω ∂μ, ∑ x ∈ window k, d ω x ≤ amount k t γ) →
      (i = 0 ∨ ∀ᵐ ω ∂μ, Pads model S k i (window k) (p ω) (d ω) (fun x => x + axisStep i)) →
      Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (d ω))
        (C * scale k t κ * S.row k) := by
  obtain ⟨B,C,e,hB,hC,he,hprice⟩ := priced_local free_at_chi hρ hr (m+2) ht.odd
  obtain ⟨D,E,hD,hE,hpair⟩ := paired_local free_at_chi (m+2) ht.odd
  obtain ⟨L,hL,t₀,hnear⟩ := near hA hρ hr hN hg ht (max B D)
  obtain ⟨J,hJ,hj⟩ := shifted_fee hA hr.le m hC he
  obtain ⟨K,hK,hk⟩ := Layer.terminal_fee hA hr.le m hE
  let U := tariff m F L (feeConstant m (F*A^2/C) * J)
  let V := tariff m F L K
  have hV : 0 < V := tariff_pos m (zero_le_one.trans hF) hL.le hK.le
  refine ⟨max U V,hV.trans_le (le_max_right ..),t₀,?_⟩
  intro k S h i t hik ht₀ Ω _ μ a p ha d hd hw hp
  obtain ⟨hm,hs,hsep,b,hb,hsb,hl⟩ := hnear i k t hik ht₀ h.record
  have hn := (amount_pos k t γ).le
  have hn' := amount_le k t hγ
  have hε := scale_pos k t α
  have hy := threshold ht k t
  have hu := (scale_pos k t κ).le
  have hz := row_nonneg S k
  rcases hp with rfl | hp
  · rw [zero_add] at hik
    subst t
    have hf := far ht hK.le (hk k _ hs h.record _ hn hn')
    have hh := h.terminal hb hD (one_le_pow₀ one_le_two) (hsb D (le_max_right ..))
      hE hn hε hy hl hf (fun z hmem => hpair h.indexed h.upper h.compare hm z hmem _)
      ha hd hw
    exact hh.mono (Filter.Eventually.of_forall fun _ => le_rfl)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right U V) hu) hz)
  have hf := far ht hJ.le (hj i k _ t hik hs h.record _ hn)
  have hh := h.pay (by omega : i ≤ k) hb hB (one_le_pow₀ one_le_two)
    (hsb B (le_max_left ..)) hC he.le hn hn' hε hy hl hf
    (fun z hmem => hprice h.indexed h.upper h.compare hm z hmem _ _ hsep) ha hd hw hp
  exact hh.mono (Filter.Eventually.of_forall fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left U V) hu) hz)

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
