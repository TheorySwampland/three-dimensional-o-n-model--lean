module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Conditional
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Bond
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Oscillation

/-! Changing an amplitude in one isolated block only costs the oscillation
of the test on that block, os/vector/patch.md, lines 43–45. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Sign (Assignment)
open Amplitude (prob prob_pos sum_prob read put put_read value w w_pos mass outside)
open Replacement (signAt exchange exchange_involutive)

variable {D Λ : Finset Site} {z y : Site → ℝ}

private theorem w_isolated (h : D ⊆ Λ) (hsep : ∀ x ∈ neighborhood D, x ∈ Λ → x ∈ D)
    (β : ℝ) (z : Site → ℝ) (b : Assignment Λ) (a : Assignment D) :
    w β z (put h b a) = outside β D z b * w β z a := by
  rw [w_put]
  have he (x : Site) (hx : x ∈ neighborhood D) : freeze D z b x = z x := by
    by_cases hd : x ∈ D
    · simp [freeze, hd]
    have hl : x ∉ Λ := fun hl => hd (hsep x hx hl)
    simp [freeze, hd, value, signAt, hl]
  have hw := Amplitude.energy_congr (D := D) (f := value (freeze D z b) a) (g := value z a)
    fun x hx => congrArg (· * signAt a x) (he x hx)
  rw [w, w, hw]

theorem mean_exchange (h : D ⊆ Λ) (hsep : ∀ x ∈ neighborhood D, x ∈ Λ → x ∈ D)
    (β : ℝ) (he : ∀ x ∉ D, z x = y x) (F : Assignment Λ → ℝ) :
    mean β Λ y F = mean β Λ z (fun b => mean β D y (fun a => F (put h b a))) := by
  have hw (p : Assignment Λ × Assignment D) :
      w β z (exchange h p).2 * w β y (exchange h p).1 = w β y p.2 * w β z p.1 := by
    rcases p with ⟨b, a⟩
    change w β z (read h b) * w β y (put h b a) = w β y a * w β z b
    have ho : outside β D z b = outside β D y b := by
      have hs := Amplitude.energy_outside (D := D) (Λ := Λ) (f := value z b) (g := value y b)
        fun x hx => congrArg (· * signAt b x) (he x hx)
      rw [outside, outside, hs]
    have hb := w_isolated h hsep β z b (read h b)
    rw [put_read, ho] at hb
    rw [w_isolated h hsep β y b a, hb]
    ac_rfl
  have hm : mass β D z * mass β Λ y = mass β D y * mass β Λ z := by
    let G (p : Assignment Λ × Assignment D) := w β z p.2 * w β y p.1
    have hi : (∑ p, G p) = ∑ p, G (exchange h p) :=
      (Equiv.sum_comp (exchange_involutive h).toPerm G).symm
    simpa only [G, hw, Fintype.sum_prod_type, ← Finset.sum_mul, ← Finset.mul_sum, mass] using hi
  have hp (p : Assignment Λ × Assignment D) :
      prob β z (exchange h p).2 * prob β y (exchange h p).1 = prob β y p.2 * prob β z p.1 := by
    rw [prob, prob, prob, prob, div_mul_div_comm, div_mul_div_comm, hw, hm]
  let G (p : Assignment Λ × Assignment D) := F p.1 * (prob β z p.2 * prob β y p.1)
  calc
    _ = ∑ p, G p := by
      simp only [G, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_prob, one_mul, mean]
    _ = ∑ p, G (exchange h p) := (Equiv.sum_comp (exchange_involutive h).toPerm G).symm
    _ = _ := by
      simp only [G, hp, Fintype.sum_prod_type, mean, Finset.sum_mul, mul_assoc]
      rfl

theorem mean_oscillation (h : D ⊆ Λ) (hsep : ∀ x ∈ neighborhood D, x ∈ Λ → x ∈ D)
    (β : ℝ) (hz : ∀ x, |z x| ≤ 1) (hy : ∀ x, |y x| ≤ 1) {i : Site} (hi : i ∈ D)
    (he : ∀ x, x ≠ i → z x = y x) (F : Assignment Λ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (ho : ∀ b c : Assignment Λ, (∀ j : ↥Λ, j.val ∉ D → b j = c j) → |F b - F c| ≤ M) :
    |mean β Λ z F - mean β Λ y F| ≤ 12 * |β| * M * |z i - y i| := by
  have hb (b : Assignment Λ) :
      |mean β D z (fun a => F (put h b a)) - mean β D y (fun a => F (put h b a))| ≤
        12 * |β| * M * |z i - y i| := by
    have hu (a c : Assignment D) : |F (put h b a) - F (put h b c)| ≤ M := by
      exact ho _ _ fun j hj => by simp [put, hj]
    have hq := oscillation_same (fun a : Assignment D => w_pos β z a) (fun a => w_pos β y a)
      hM (show 0 ≤ 6 * |β| by positivity) (abs_nonneg (z i - y i))
      (abs_log_w_sub β he hz hy) (u := fun a => F (put h b a)) hu
    have eq (u : Site → ℝ) (G : Assignment D → ℝ) :
        mean β D u G = (∑ a, w β u a * G a) / (∑ a : Assignment D, w β u a) := by
      simp only [mean, prob, div_mul_eq_mul_div, ← Finset.sum_div, mass, mul_comm (G _)]
    rw [eq, eq]
    exact hq.trans_eq (by ring)
  have he' : ∀ x ∉ D, z x = y x := fun x hx => he x (fun hxi => hx (hxi ▸ hi))
  rw [mean_exchange h hsep β he' F, mean_exchange h hsep β (z := z) (y := z) (fun _ _ => rfl) F]
  unfold mean
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hn := sum_prob β Λ z
  calc
    _ ≤ ∑ b : Assignment Λ, (12 * |β| * M * |z i - y i|) * prob β z b := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [← sub_mul, abs_mul, abs_of_pos (prob_pos _ _ _)]
      exact mul_le_mul_of_nonneg_right (hb b) (prob_pos _ _ _).le
    _ = _ := by rw [← Finset.mul_sum, hn, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
