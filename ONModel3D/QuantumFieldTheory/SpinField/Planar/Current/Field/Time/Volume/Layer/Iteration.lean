module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Decay

/-! Charge the sound part at the current displacement, then
charge all rejected points one displacement lower. This argument
does not require any nesting of the rejected sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

open MeasureTheory NonGaussian
open Twist.Row.Retain (Arrival)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival}
    {k i t t₀ : ℕ} {M γ κ W C : ℝ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ} {d : Ω → Site → ℝ}

theorem Single.all (hs : Single ν S k M γ κ W C t₀) (hb : Bad ν S k γ W t₀)
    (ho : S.o = 0) (hγ : γ ≤ 1) (hκ : 0 < κ) (hW : 0 ≤ W) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hi : i+t = k) (ht : t₀ ≤ t) (h : Dominated S.graph S.q S.a μ a p)
    (hd : ∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ d ω x ∧ d ω x ≤ 1)
    (hw : Paid μ (fun ω => weighted S (window k) (a ω) (p ω) (d ω))
      (W * ((2:ℝ)^k)^3 * ((2:ℝ)^t)^(-γ) * S.row k)) :
    Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (d ω))
      (total κ C * ((2:ℝ)^t)^(-κ) * M * S.row k) := by
  induction i generalizing t d with
  | zero =>
    have hy : 0 ≤ S.row k := Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..
    exact (hs _ _ hi ht h d hd (.inl rfl) hw).mono (Filter.Eventually.of_forall fun _ => le_rfl)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (cost_le hκ hC) (by positivity)) hM) hy)
  | succ i ih =>
    let w (ω : Ω) := sound ν S (i+1) (p ω) (d ω)
    have hw' : ∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ w ω x ∧ w ω x ≤ 1 := by
      filter_upwards [hd] with ω hω
      intro x hx
      have he := sound_le ν S (i+1) (p ω) (hω x hx).1
      exact ⟨he.1,he.2.trans (hω x hx).2⟩
    have hl := hs _ _ hi ht h w hw'
      (.inr (Filter.Eventually.of_forall fun _ => sound_pads ho (by omega) _ _))
      (hw.sound (hd.mono fun _ hω x hx => (hω x hx).1) ν (i+1))
    have hw'' := (hb _ _ hi ht h).mono (Filter.Eventually.of_forall fun _ => le_rfl)
      (next_mass hγ hW S k t)
    have hr := ih (t := t+1) (d := fun ω => Chart.bad ν S (i+1) (p ω)) (by omega) (by omega)
      (Filter.Eventually.of_forall fun ω x _ => Chart.bad_range ν S (i+1) (p ω) x) hw''
    exact h.split (hd.mono fun _ hω x hx => (hω x hx).2) hl hr
      (next_cost hκ C M (S.row k) t).le

theorem Single.bad (hs : Single ν S k M γ κ W C t₀) (hb : Bad ν S k γ W t₀)
    (ho : S.o = 0) (hγ : γ ≤ 1) (hκ : 0 < κ) (hW : 0 ≤ W) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hi : i+t = k) (ht : t₀ ≤ t) (h : Dominated S.graph S.q S.a μ a p) :
    Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (Chart.bad ν S i (p ω)))
      (total κ C * ((2:ℝ)^t)^(-κ) * M * S.row k) := by
  have hy : 0 ≤ S.row k := Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..
  refine hs.all hb ho hγ hκ hW hC hM hi ht h
    (Filter.Eventually.of_forall fun ω x _ => Chart.bad_range ν S i (p ω) x) ?_
  exact (hb _ _ hi ht h).mono (Filter.Eventually.of_forall fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (half_le_self hW) (by positivity)) (by positivity)) hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
end
