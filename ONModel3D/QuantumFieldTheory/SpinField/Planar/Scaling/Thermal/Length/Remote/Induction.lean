module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Feasible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Final

/-! Strong induction through the last peak below an arbitrary
earlier dyadic scale. The factor used for the past is fixed before
the threshold or the maximum delay enters the argument. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Critical
open Weak (Peak quotient scaleCost)

theorem peak_induction {l : ℕ} (hl : 4 ≤ l) :
    ∃ C ≥ (1:ℝ), ∀ R ≥ (0:ℝ), ∃ A > (0:ℝ), ∀ K ≥ A,
      (∀ β : Band, ∀ i, Peak β i → R < quotient β (2^i) →
        (∀ j < i, Feasible β (C*K) l j) → Feasible β K l i) →
      Peaks K R l := by
  obtain ⟨n,hn⟩ := exists_nat_gt slidingConstant
  let D := max 4 n
  have hD : 4 ≤ D := le_max_left ..
  have hs : slidingConstant ≤ D := hn.le.trans (Nat.cast_le.mpr (le_max_right ..))
  let C := max 1 (1372 * scaleCost D)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C,hC,fun R hR => ?_⟩
  obtain ⟨A,hA,hb⟩ := cheap hl hD hs hR
  refine ⟨A,hA,fun K hK hstep β => ?_⟩
  have h₀ := hA.le.trans hK
  suffices ∀ i, Peak β i → Feasible β K l i from fun i h _ => this i h
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hp
    rcases le_or_gt (quotient β (2^i)) R with hq|hq
    · exact (hb β i (.inr hq)).mono hK
    apply hstep β i hp hq
    intro j hj
    rcases lt_or_ge (2^j) D with hm|hm
    · exact (hb β j (.inl hm)).mono (hK.trans (le_mul_of_one_le_left h₀ hC))
    obtain ⟨m,hm',hj',hu⟩ := Weak.pick (in_band β.property) (by omega : 1 ≤ D) hm
    have h₁ : m ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_left _ (show 0 < D by omega)).trans hj')
    refine ((ih m (h₁.trans_lt hj) hm').compare h₀ hl hD hs hj' hu).mono ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
      (le_max_right (1:ℝ) (1372 * scaleCost D)) h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
