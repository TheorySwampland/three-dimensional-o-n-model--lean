module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale

open Asymptotics Filter
open Meet.Weight (actual)

variable {H : ℝ → ℝ} {s₀ ℓ β K : ℝ} {l : Filter ℕ} {D : ℕ → ℝ}

local notation "w" => Speed.cost H β s₀ ℓ
local notation "T" => Speed.time s₀ ℓ

private theorem cost_three {B A s z : ℝ} (hℓ : 0 < ℓ) (hβ : 0 < β) (hA : 1 ≤ A)
    (h : ∀ a ≥ B, ∀ b ∈ Set.Icc a (a+ℓ), H b ≤ A * H a)
    (hs : max 0 B ≤ s) (hz : z ∈ Set.Icc s (s+3*ℓ)) :
    H z + Speed.error β z ≤ A^3 * (H s + Speed.error β s) := by
  let a := max s (z-2*ℓ)
  let b := max a (z-ℓ)
  have ha : a ∈ Set.Icc s (s+ℓ) :=
    ⟨le_max_left _ _, max_le (by linarith only [hℓ]) (by linarith only [hz.2])⟩
  have hb : b ∈ Set.Icc a (a+ℓ) :=
    ⟨le_max_left _ _, max_le (by linarith only [hℓ])
      (by linarith only [le_max_right s (z-2*ℓ)])⟩
  have hzb : z ∈ Set.Icc b (b+ℓ) :=
    ⟨max_le (max_le hz.1 (by linarith only [hℓ])) (by linarith only [hℓ]),
      by linarith only [le_max_right a (z-ℓ)]⟩
  have hs' := (le_max_right (0 : ℝ) B).trans hs
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hH : H z ≤ A^3 * H s := calc
    _ ≤ A * H b := h b (hs'.trans (ha.1.trans hb.1)) z hzb
    _ ≤ A * (A * H a) := mul_le_mul_of_nonneg_left (h a (hs'.trans ha.1) b hb) hA0
    _ ≤ A * (A * (A * H s)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h s hs' a ha) hA0) hA0
    _ = _ := by ring
  have hs0 := (le_max_left (0 : ℝ) B).trans hs
  have he := Speed.error_antitone hβ hs0 (hs0.trans hz.1) hz.1
  rw [mul_add]
  exact add_le_add hH (he.trans (le_mul_of_one_le_left (Speed.error_pos β s).le (one_le_pow₀ hA)))

private theorem depth_positive (hw : Meet.PositiveScale l w) (hc : Common l w D) :
    ∀ᶠ n in l, 1 ≤ actual w D n := by
  obtain ⟨h₁, h₂, _⟩ := Meet.Weight.separation hw hc.nonneg hc.room
  filter_upwards [hw.large, (h₁.trans h₂).bound one_pos] with n hn hb
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs] at hb
  exact Nat.one_le_cast.mp (hn.trans ((le_abs_self _).trans hb))

/-- The real-time speed cost is controlled by the mesh cost at every restart
depth, uniformly through a perturbation by up to one mesh step. -/
theorem cost_close (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ) (hl : l ≤ atTop)
    (hw : Meet.PositiveScale l w) (hc : Common l w D) (hu : Uniform l w K) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ n in l, let k := actual w D n
      ∀ x ∈ Set.Icc (T n) (T (n+1)), ∀ i ≤ k, ∀ z : ℝ,
        |z - (x - ℓ*k + ℓ*i)| ≤ ℓ →
          H z + Speed.error β z ≤ C * w n * (2 : ℝ)^(k-i) := by
  obtain ⟨A, hA, hcomp⟩ := hH.compare
  obtain ⟨B, hB⟩ := eventually_atTop.mp hcomp
  have hAl : 0 < A := zero_lt_one.trans_le hA
  have hKl : 0 < K := zero_lt_one.trans_le hK
  have hlag : Tendsto (fun n => n - actual w D n) l atTop := by
    simpa only [Nat.add_zero] using (Seed.lag hw hc 0).mono_right hl
  have htail : Tendsto (fun n => T (n - actual w D n - 1)) l atTop :=
    (Speed.tendsto_time s₀ hℓ).comp ((tendsto_sub_atTop_nat 1).comp hlag)
  refine ⟨A^3 * K * 2, by positivity, ?_⟩
  filter_upwards [hc.growth hw hu hK (hH.cost_nonneg β s₀) (Real.log_pos one_lt_two) 2,
    depth_positive hw hc, hlag.eventually_ge_atTop 1,
    htail.eventually_ge_atTop (max 0 B)] with n hg hk hkn hstart
  intro k x hx i hi z hz
  let j := n-k+i-1
  have hnk : k ≤ n := by change 1 ≤ n-k at hkn; omega
  have hj : j+1 = n-k+i := by change 1 ≤ n-k at hkn; dsimp [j]; omega
  have hdist : Nat.dist n j = k-i+1 := by
    change 1 ≤ n-k at hkn
    unfold Nat.dist
    dsimp [j]
    omega
  have hjdist : (Nat.dist n j : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show Nat.dist n j ≤ 2*k by rw [hdist]; omega)
  have hbase : max 0 B ≤ T j := by
    change max 0 B ≤ T (n-k-1) at hstart
    refine hstart.trans ?_
    unfold Speed.time
    have hidx : n-k-1 ≤ j := by dsimp [j]; omega
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hidx) hℓ.le)
  have hjtime : T j + ℓ = T n - ℓ*k + ℓ*i := by
    rw [← Speed.time_succ, hj]
    simp only [Speed.time, Nat.cast_add, Nat.cast_sub hnk]
    ring
  have hx' : x ≤ T n + ℓ := by rw [← Speed.time_succ]; exact hx.2
  have hz' := abs_le.mp hz
  have hzj : z ∈ Set.Icc (T j) (T j+3*ℓ) :=
    ⟨by linarith only [hz'.1, hx.1, hjtime], by linarith only [hz'.2, hx', hjtime]⟩
  have hlocal : H z + Speed.error β z ≤ A^3 * w j :=
    cost_three hℓ hβ hA (fun a ha b hb => (hB a ha b hb).2) hbase hzj
  have hwj := (hg j hjdist).1
  rw [hdist, mul_comm (Real.log 2), Real.exp_natCast_mul, Real.exp_log two_pos, pow_succ] at hwj
  calc
    _ ≤ A^3 * w j := hlocal
    _ ≤ A^3 * (K * w n * ((2 : ℝ)^(k-i) * 2)) :=
      mul_le_mul_of_nonneg_left hwj (pow_nonneg hAl.le _)
    _ = _ := by ring

theorem cost_real (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ) (hl : l ≤ atTop)
    (hw : Meet.PositiveScale l w) (hc : Common l w D) (hu : Uniform l w K) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ n in l, let k := actual w D n
      ∀ x ∈ Set.Icc (T n) (T (n+1)), ∀ i ≤ k, let y := x - ℓ*k + ℓ*i
        H y + Speed.error β y ≤ C * w n * (2 : ℝ)^(k-i) := by
  obtain ⟨C, hC, h⟩ := cost_close hℓ hβ hH hl hw hc hu hK
  exact ⟨C, hC, h.mono fun _ hn x hx i hi =>
    hn x hx i hi _ (by simpa only [sub_self, abs_zero] using hℓ.le)⟩

theorem cost_near (hℓ : 1 ≤ ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ) (hl : l ≤ atTop)
    (hw : Meet.PositiveScale l w) (hc : Common l w D) (hu : Uniform l w K) (hK : 1 ≤ K) :
    ∃ C > 0, ∀ᶠ n in l, let k := actual w D n
      ∀ x ∈ Set.Icc (T n) (T (n+1)), ∀ i ≤ k, ∀ z : ℝ,
        |z - (x - ℓ*k + ℓ*i)| ≤ 1 →
          H z + Speed.error β z ≤ C * w n * (2 : ℝ)^(k-i) := by
  obtain ⟨C, hC, h⟩ := cost_close (zero_lt_one.trans_le hℓ) hβ hH hl hw hc hu hK
  exact ⟨C, hC, h.mono fun _ hn x hx i hi z hz => hn x hx i hi z (hz.trans hℓ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale
end
