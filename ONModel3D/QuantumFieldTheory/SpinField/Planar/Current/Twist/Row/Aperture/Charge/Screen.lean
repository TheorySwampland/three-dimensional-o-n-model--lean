module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Penalty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence.Adaptive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Subsequence.Uniform

/-! Choose the short-time cutoff before the separation scale and
the inner radius. The exceptional mass estimate is uniform on every
sufficiently large finite graph at each member of the sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover

open Filter NonGaussian
open IntegerCharge.Growth.History (State)
open Scaling.Record.Contact (Annulus TimeBound Late region clock clock_pos returns)
open Saving (Cell)
open scoped ENNReal

variable {ν : State} {V : Annulus} {p A K C η τ : ℝ} {B N k j d l : ℕ}

private theorem room (hk : V.L ≤ k) (hd : k+4 ≤ d) (hj : d ≤ j) :
    2 * (2:ℝ)^(j-d) < 2^(j-k)/4 ∧ (2:ℝ)^(j-k)/4 ≤ 2^j ∧
      (2:ℝ)^(j-k)/4 ≤ V.a/2 * 2^j := by
  have ha := V.small (i := j-k) (j := j) (by omega)
  have hb := pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) (Nat.sub_le j k)
  have hc := pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) (by omega : j-d+4 ≤ j-k)
  rw [pow_add] at hc
  refine ⟨?_,?_,?_⟩
  · linarith only [hc,show (0:ℝ) < 2^(j-d) by positivity]
  · linarith only [hb,show (0:ℝ) < 2^(j-k) by positivity]
  · linarith only [ha,show (0:ℝ) < 2^(j-k) by positivity]

private theorem combine {X Y : ℝ≥0∞} {G R : ℝ} (hη : 0 < η) (hG : 0 < G)
    (hτ : 8*C*τ = η/12)
    (hh : X ≤ 4 * (ENNReal.ofReal (8*C*τ*G) + Y + ENNReal.ofReal R))
    (hy : Y ≤ ENNReal.ofReal (η/12*G)) (hr : R ≤ η/12*G) :
    X ≤ ENNReal.ofReal (η*G) := by
  rw [hτ] at hh
  refine (hh.trans (mul_le_mul_right
    (add_le_add (add_le_add le_rfl hy) (ENNReal.ofReal_le_ofReal hr)) _)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

theorem penalty (hν : IsFreeBoundaryState betaChi ν)
    (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : TimeBound ν B K)
    (V : Annulus) (u : ℕ → ℕ) (hu : Tendsto u atTop atTop) (hl : Late ν V u)
    (hBound : PenaltyBound ν V) :
    ∀ᶠ k : ℕ in atTop, ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ l : ℕ in atTop, ∀ᶠ b : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
        (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ region V (u n)),
          Saving.Amplitude.penalty ν V N (u n) ((2:ℝ)^(u n-k)/4)
            ((2:ℝ)^(u n-b)) ((2:ℝ)^(u n-l)) (τ * clock ν (u n)) x) ≤
          ENNReal.ofReal (η * clock ν (u n)) := by
  obtain ⟨M,hM,hw⟩ := Subsequence.uniform hν hp hA hg hB hK hh
  obtain ⟨D,hr⟩ := Subsequence.adaptive hν hp hA hg hM hw
  have hs : ∀ᶠ d : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
      ∀ᶠ j : ℕ in atTop, ∀ᶠ N in atTop, ShortAt ν V N j d C :=
    short hν hp hA hg hB hK hh V
  filter_upwards [eventually_ge_atTop V.L] with k hk η hη
  have he : 0 < η/12 := by positivity
  obtain ⟨d,hd,⟨F,hF,hf⟩,ht⟩ := ((eventually_ge_atTop (k+4)).and
    (hs.and (hl k 2 (1/4) (η/12) two_pos (by norm_num) he))).exists
  let τ := η/12 / (8*F)
  have hτ : 0 < τ := by unfold τ; positivity
  have htau : 8*F*τ = η/12 := mul_div_cancel₀ _ (by positivity)
  have hv := Chosen.high hν (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num) hr V he hτ
  refine ⟨τ,hτ,?_⟩
  filter_upwards [eventually_ge_atTop d,hv] with l hdl hhigh
  filter_upwards [eventually_ge_atTop l] with b hb
  filter_upwards [hu.eventually (eventually_ge_atTop l),hu.eventually hf,
    hu.eventually hhigh,ht] with n hn h₁ h₂ h₃
  obtain ⟨h₄,h₅,h₆⟩ := room hk hd (hdl.trans hn)
  have hx := pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) (Nat.sub_le_sub_left hb (u n))
  filter_upwards [h₁,h₂,h₃] with N hshort hocc hret
  rw [one_div,inv_mul_eq_div] at hret
  exact combine hη (clock_pos hν _) htau
    (hBound hdl hn hF hτ (by positivity) hx h₄ h₅ h₆ hshort) hocc hret

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Cover
