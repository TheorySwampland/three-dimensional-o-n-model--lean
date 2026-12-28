module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Bound.Due

/-! A common clock bound for a weighted sample below its quota.
The terminal displacement can be handled without dipoles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)
open Twist.Row.Retain.Calm (Priced Paired)
open Bridge.Chain.Adaptive (axisStep padUnit)
open Relative (duration)
open Threshold (free_at_chi)


variable {S : Arrival} {ρ A F C n ε Y L J e : ℝ} {N k i m b B ℓ : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ}
    {d : Ω → Site → ℝ}

theorem Ready.pay (h : Ready S ρ A F N k) (hi : i ≤ k) (hb : b ≤ k)
    (hB : 1 ≤ B) (hℓ : 1 ≤ ℓ) (hs : B*ℓ+2*ℓ ≤ 2^b)
    (hC : 0 < C) (he : 0 ≤ e) (hn : 0 ≤ n) (hn' : n ≤ cells k)
    (hε : 0 < ε) (hy : ε ≤ Y)
    (hl : ((2:ℝ)^k/2^b)^(3/(N:ℝ)) * duration model ρ b ≤ L * Y)
    (hj : (ε^(m+1))⁻¹ * (cells k * (tupleFee model ρ m ℓ i C e * (n^m * cells k))) ≤ J * Y)
    (ht : ∀ z ∈ S.panel k, Priced model ρ (m+2) B C S k (S.panel k : Set S.I) z ℓ i e)
    (ha : Dominated S.graph S.q S.a μ a p)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ d ω x ∧ d ω x ≤ 1)
    (hw : ∀ᵐ ω ∂μ, ∑ x ∈ window k, d ω x ≤ n)
    (hp : ∀ᵐ ω ∂μ, Pads model S k i (window k) (p ω) (d ω) (fun x => x + axisStep i)) :
    Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (d ω))
      (tariff m F L (feeConstant m (F * A^2 / C) * J) * Y * S.row k) := by
  let T := tupleFee model ρ m ℓ i C e
  let D := feeConstant m (F * A^2 / C)
  have hF := zero_le_one.trans h.positive
  have hD : 0 ≤ D := (feeConstant_pos m (by positivity : 0 ≤ F * A^2 / C)).le
  have hT : 0 ≤ T := tupleFee_nonneg free_at_chi hC he ρ m ℓ i
  have hz := (cells_pos k).le
  have hf : T * fare S (window k) S.q (fun x => x + axisStep i) S.a m (padUnit model ρ i C) n ≤
      T * (D * (n^m * cells k)) * S.row k := by
    rw [mul_assoc T _ (S.row k)]
    exact mul_le_mul_of_nonneg_left (h.fare_le hi hC hn hn' m) hT
  have hj' : (ε^(m+1))⁻¹ * (cells k * (T * (D * (n^m * cells k)))) ≤ D * J * Y := by
    rw [mul_assoc D J Y]
    exact le_trans (le_of_eq (by unfold T; ring)) (mul_le_mul_of_nonneg_left hj hD)
  obtain ⟨H,hH,hh⟩ := h.due_le hb hs hε hy hl (by positivity) hf hj'
  exact (ha.with_pads free_at_chi h.indexed h.inside h.compare h.window_subset
    h.nonneg h.upper hH hd hw hp hB hℓ hε hn hC he ht).mono
      (Filter.Eventually.of_forall fun _ => le_rfl) hh

theorem Ready.terminal (h : Ready S ρ A F N k) (hb : b ≤ k)
    (hB : 1 ≤ B) (hℓ : 1 ≤ ℓ) (hs : B*ℓ+2*ℓ ≤ 2^b)
    (hC : 0 < C) (hn : 0 ≤ n)
    (hε : 0 < ε) (hy : ε ≤ Y)
    (hl : ((2:ℝ)^k/2^b)^(3/(N:ℝ)) * duration model ρ b ≤ L * Y)
    (hj : (ε^(m+1))⁻¹ * (cells k * terminalFee model m ℓ C n) ≤ J * Y)
    (ht : ∀ z ∈ S.panel k, Paired model (m+2) B C S (S.panel k : Set S.I) z ℓ 1)
    (ha : Dominated S.graph S.q S.a μ a p)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ d ω x ∧ d ω x ≤ 1)
    (hw : ∀ᵐ ω ∂μ, ∑ x ∈ window k, d ω x ≤ n) :
    Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (d ω))
      (tariff m F L J * Y * S.row k) := by
  have hf := terminalFee_nonneg free_at_chi m ℓ hC.le hn
  obtain ⟨H,hH,hh⟩ := h.due_le hb hs hε hy hl hf (mul_le_mul_of_nonneg_left h.row_le hf) hj
  exact (ha.without_pads free_at_chi h.indexed h.inside h.window_subset
    h.nonneg h.upper hH hd hw hB hℓ hε hn hC ht).mono
      (Filter.Eventually.of_forall fun _ => le_rfl) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
