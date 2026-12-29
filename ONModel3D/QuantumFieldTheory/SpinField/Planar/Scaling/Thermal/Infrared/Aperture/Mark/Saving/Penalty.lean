module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Penalty.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Limit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the short clock before selecting the separation scale.
The return and overflow estimates then hold at this same threshold,
on every sufficiently late row and every sufficiently large box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving

open Filter NonGaussian Scaling.Record StatisticalMechanics.PhaseDiagram
open Current.Twist.Row.Aperture.Saving (Cell)
open Contact (Annulus region clock)
open scoped ENNReal Topology Classical

variable {γ : ℕ → ℝ} {u : ℕ → ℕ} {H : ℝ}
    {V : Annulus} {C η τ : ℝ} {k j d : ℕ}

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

theorem penalty (hb : Bounds) (h : Plateau γ u H) (_hH : 0 < H)
    (V : Annulus) (_hm : 20 ≤ V.a * 2^V.L) (hl : Late (row h) V u) :
    ∀ᶠ k : ℕ in atTop, ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧
      ∀ᶠ l : ℕ in atTop, ∀ᶠ b : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
        (∑ x ∈ Finset.univ.filter (fun x : Cell N => x.val ∈ region V (u n)),
          Amplitude.penalty (row h n) V N (u n) ((2:ℝ)^(u n-k)/4)
            ((2:ℝ)^(u n-b)) ((2:ℝ)^(u n-l)) (τ * clock (XY.freeState (row h n)) (u n)) x) ≤
          ENNReal.ofReal (η * clock (XY.freeState (row h n)) (u n)) := by
  filter_upwards [eventually_ge_atTop V.L] with k hk η hη
  have he : 0 < η/12 := by positivity
  obtain ⟨d,hd,⟨F,hF,hf⟩,ht⟩ := ((eventually_ge_atTop (k+4)).and
    ((Penalty.short hb V).and (hl k 2 (1/4) (η/12) two_pos (by norm_num) he))).exists
  let τ := η/12 / (8*F)
  have hτ : 0 < τ := by unfold τ; positivity
  have htau : 8*F*τ = η/12 := mul_div_cancel₀ _ (by positivity)
  have hv := Penalty.high hb h V he hτ
  refine ⟨τ,hτ,?_⟩
  filter_upwards [eventually_ge_atTop d,hv] with l hdl hhigh
  filter_upwards [eventually_ge_atTop l] with b hlb
  filter_upwards [h.large.eventually (eventually_ge_atTop l),
    h.short.eventually_le_const one_pos,hhigh,ht] with n hn hw h₂ h₃
  obtain ⟨h₄,h₅,h₆⟩ := room hk hd (hdl.trans hn)
  have hx := pow_le_pow_right₀ (one_le_two : (1:ℝ) ≤ 2) (Nat.sub_le_sub_left hlb (u n))
  filter_upwards [hf (row h n) (u n) (hdl.trans hn) hw,h₂,h₃] with N hshort hocc hret
  rw [one_div,inv_mul_eq_div] at hret
  exact combine hη (Clock.clock_pos (row h n) _) htau
    (Penalty.bound (row h n) V hdl hn hF hτ (by positivity) hx h₄ h₅ h₆ hshort) hocc hret

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving
