module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the three radii and the holding-time threshold on a
single scale sequence. The intermediate radius precedes the target
accuracy. The inner radius follows the uniform reverse cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open Filter NonGaussian Threshold Qualification Bridge Scaling.Record
open IntegerCharge.Growth.History (State)
open scoped ENNReal

variable {ν : State} {p A : ℝ}

theorem saving (hν : IsFreeBoundaryState betaChi ν) (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R) (V : Contact.Annulus)
    (hm : 20 ≤ V.a * 2^V.L) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop)
    (hPenalty : ∀ᶠ k : ℕ in atTop, ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ l : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
        ∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ Contact.region V (u n)),
          penalty ν V N (u n) ((2:ℝ)^(u n-k)/4) ((2:ℝ)^(u n-d)) ((2:ℝ)^(u n-l))
            (τ * Contact.clock ν (u n)) x ≤ ENNReal.ofReal (η * Contact.clock ν (u n)))
    (hForward : ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      ∀ x y : Cell N, dist y.val x.val < (2:ℝ)^(u n-d)/2 →
        x.val ∈ Contact.region V (u n) → y.val ∈ Contact.region V (u n) →
        mean ν V N (u n) x.val y.val
          (forward (freeGraph betaChi_pos.le (box N)) (ball x.val ((2:ℝ)^(u n-d))) x y) ≤
          ENNReal.ofReal (ε * amplitude ν (2^(u n))^2))
    (hReverse : ∀ᶠ k : ℕ in atTop, ∀ᶠ l : ℕ in atTop, ∀ τ : ℝ, 0 < τ →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
        ∀ x y : Cell N, dist y.val x.val < (2:ℝ)^(u n-d)/2 →
          x.val ∈ Contact.region V (u n) → y.val ∈ Contact.region V (u n) →
          mean ν V N (u n) x.val y.val
            (backward (freeGraph betaChi_pos.le (box N)) (ball x.val ((2:ℝ)^(u n-d)))
              (ball x.val ((2:ℝ)^(u n-k)/4))
              (separated x.val ((2:ℝ)^(u n-l)) ((2:ℝ)^(u n-k)/4)
                (τ * Contact.clock ν (u n))) x y) ≤
            ENNReal.ofReal (C * amplitude ν (2^(u n))^2)) :
    Contact.Saving ν V u := by
  obtain ⟨U,hU,ho⟩ := Contact.occupation hν (by linarith only [hp] : 1 < p) hA hg hm
  filter_upwards [eventually_ge_atTop V.L,hPenalty,hReverse] with k hk ht hr ε he
  obtain ⟨τ,hτ,hp'⟩ := ht (ε / U) (div_pos he hU)
  obtain ⟨l,hp'',hr'⟩ := (hp'.and hr).exists
  obtain ⟨C,hC,hb⟩ := hr' τ hτ
  have hf := hForward (ε / (C / ε)) (by positivity)
  obtain ⟨d,hd,hP,hF,hB⟩ :=
    ((eventually_ge_atTop (max l (k+2))).and (hp''.and (hf.and hb))).exists
  obtain ⟨hld,hkd⟩ := max_le_iff.mp hd
  refine ⟨d,?_⟩
  filter_upwards [hu.eventually (eventually_ge_atTop d),hP,hF,hB] with n hn hP' hF' hB'
  have hL := Forward.fourth hkd hn
  have hl : (2:ℝ)^(u n-d) ≤ (2:ℝ)^(u n-l) := pow_le_pow_right₀ one_le_two (by omega)
  have hS := Contact.inside_scale hm (show u n-k+V.L ≤ u n by omega)
  have hz : 0 < (2:ℝ)^(u n-k) := by positivity
  filter_upwards [ho (u n) (by omega),hP',hF',hB'] with N hO hT hF'' hB''
  exact reverse_of_pair hν hU he hL hl (by linarith only [hS,hz]) (by linarith only [hS,hL,hz])
    hO hT hC hF'' hB''

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
