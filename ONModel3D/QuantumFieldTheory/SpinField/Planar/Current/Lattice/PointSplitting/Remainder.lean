module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Iterate

/-!
# A bounded multiple with a small remainder

For each accuracy one multiple of the current works at all radii beyond a
fixed multiple of the length of the pair. Its size is bounded independently
of the pair and of the accuracy.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε T B A : ℝ}

/-- The first bound, uniform in the direction and in the larger radius. -/
def StartBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : ℝ) (N : ℕ) : Prop :=
  ∀ ξ : Site, N ≤ reach ξ → ∀ k : ℕ, 2 * reach ξ ≤ k →
    (reach ξ : ℝ) ^ 2 * prediction (pair ν ξ 0) k ≤ A

theorem start_envelope {ξ : Site} {N R : ℕ} (hs : StartBound ν A N) (hξ : N ≤ reach ξ)
    (hr : 0 < reach ξ) (hA : 0 < A) (hε : 0 < ε) :
    Envelope ν ξ 0 ε ((R : ℝ) ^ 2 * A) (R * reach ξ) := by
  intro k h₁ h₂
  have hk : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h₂' : (k : ℝ) ≤ R * reach ξ := by exact_mod_cast h₂
  rw [residual_zero]
  have hp := hs ξ hξ k (by omega)
  have hone : 1 ≤ (((R * reach ξ : ℕ) : ℝ) / k) ^ ε := by
    refine Real.one_le_rpow ?_ hε.le
    rw [one_le_div hk]
    exact_mod_cast h₂
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hone)
  calc
    _ ≤ ((R : ℝ) * reach ξ) ^ 2 * prediction (pair ν ξ 0) k :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk.le h₂' 2) (prediction_nonneg _ _)
    _ = (R : ℝ) ^ 2 * ((reach ξ : ℝ) ^ 2 * prediction (pair ν ξ 0) k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (sq_nonneg _)

/-- A doubling scale just above a given radius. -/
theorem dyadic_above {s L i : ℕ} (hs : 0 < s) (h : 2 ^ i * s ≤ L) :
    ∃ j, i ≤ j ∧ L ≤ 2 ^ j * s ∧ 2 ^ j * s ≤ 2 * L := by
  have he : ∃ j, L ≤ 2 ^ j * s :=
    ⟨L, (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hs)⟩
  let j := Nat.find he
  have hj : L ≤ 2 ^ j * s := Nat.find_spec he
  by_cases hij : i < j
  · refine ⟨j, hij.le, hj, ?_⟩
    have hlt := Nat.find_min he (m := j - 1) (by omega)
    rw [not_le] at hlt
    have hd : 2 ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    rw [hd, mul_assoc]
    omega
  · refine ⟨i, le_rfl, hj.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (not_lt.mp hij))),
      by omega⟩

/-- The small remainder at every accuracy. -/
theorem remainder (hr : Reduces ν ε T) (hε : 0 < ε) (hT : 0 < T) (hB : 0 < B) (hA : 0 < A)
    {N₁ N₂ : ℕ} (hs : StartBound ν A N₁) (hb : MiddleBound B N₂) :
    ∃ D : ℝ, 0 < D ∧ ∀ e : ℝ, 0 < e → ∃ N : ℕ, ∀ ξ : Site, N ≤ reach ξ →
      ∃ t : Point 2, (∀ i, |t i| ≤ D) ∧ ∀ L : ℕ, N * reach ξ ≤ L →
        (L : ℝ) ^ 2 * prediction (residual ν ξ t) L ≤ e := by
  obtain ⟨u, hu, hu', hp⟩ := exists_fraction hε (3 * T * B)
  let θ : ℝ := 2 ^ (-(ε / 2))
  have hθ : 0 < θ := by positivity
  have hθ' : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hp' : 0 < 1 - θ := sub_pos.mpr hθ'
  obtain ⟨N₀, hN₀⟩ := hr θ hθ u hu
  let R := max N₀ 16
  let m : ℝ := (R : ℝ) ^ 2 * A
  have hR : 0 < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
  have hm : 0 < m := by positivity
  let D := T * m / (1 - θ)
  have hD : 0 < D := by positivity
  refine ⟨D, hD, fun e he => ?_⟩
  have hlim : Tendsto (fun i : ℕ => θ ^ i * (m * 2 ^ ε + 3 * D * B)) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ').mul_const _
  obtain ⟨i, hi⟩ := (hlim.eventually_le_const he).exists
  refine ⟨max (max N₁ N₂) (max (2 ^ i * R) 1), ?_⟩
  intro ξ hξ
  have h₁ : N₁ ≤ reach ξ := (le_max_left _ _).trans ((le_max_left _ _).trans hξ)
  have h₂ : N₂ ≤ reach ξ := (le_max_right _ _).trans ((le_max_left _ _).trans hξ)
  have h₃ : 2 ^ i * R ≤ reach ξ := (le_max_left _ _).trans ((le_max_right _ _).trans hξ)
  have h₄ : 0 < reach ξ := (le_max_right _ _).trans ((le_max_right _ _).trans hξ)
  have hR' : R ≤ 2 ^ i * R := Nat.le_mul_of_pos_left _ (by positivity)
  have h₅ : N₀ ≤ reach ξ := (le_max_left _ _).trans (hR'.trans h₃)
  have hbase : N₀ * reach ξ ≤ R * reach ξ := Nat.mul_le_mul_right _ (le_max_left _ _)
  obtain ⟨t, ht₀, ht, hd⟩ := multiples (ν := ν) (ξ := ξ) (θ := θ) (T := T)
    (start_envelope (R := R) hs h₁ h₄ hA hε) fun j t hE => by
      obtain ⟨t', h, h'⟩ := envelope_step hε hT hB hb h₂ h₄ hu hu' hp (hN₀ ξ h₅)
        (hbase.trans (Nat.le_mul_of_pos_left _ (by positivity))) (by positivity) hE
      refine ⟨t', ?_, h'⟩
      rw [show m * θ ^ (j + 1) = θ * (m * θ ^ j) by ring,
        show 2 ^ (j + 1) * (R * reach ξ) = 2 * (2 ^ j * (R * reach ξ)) by ring]
      exact h
  have hg (c : Fin 3) {i j : ℕ} (hij : i ≤ j) : |t i c - t j c| ≤ D * θ ^ i :=
    geometric_change (t := fun j => t j c) (D := T * m) hθ hθ' (by positivity)
      (fun j => (hd j c).trans_eq (mul_assoc T m (θ ^ j)).symm) hij
  refine ⟨t i, fun c => ?_, fun L hL => ?_⟩
  · have h := hg c (Nat.zero_le i)
    rw [ht₀, Pi.zero_apply, zero_sub, abs_neg, pow_zero, mul_one] at h
    exact h
  have hL' : 2 ^ i * (R * reach ξ) ≤ L := by
    refine le_trans ?_ hL
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((le_max_left _ _).trans (le_max_right _ _))
  have hs₀ : 0 < R * reach ξ := Nat.mul_pos (by omega) h₄
  obtain ⟨j, hij, hj, hj'⟩ := dyadic_above hs₀ hL'
  have h16 : 16 * reach ξ ≤ L := by
    refine le_trans (Nat.mul_le_mul_right _ (le_max_right N₀ 16)) (le_trans ?_ hL')
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hL₀ : 0 < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hE := ht j L h16 hj
  have hratio : ((2 ^ j * (R * reach ξ) : ℕ) : ℝ) / L ≤ 2 := by
    rw [div_le_iff₀ hL₀]
    exact_mod_cast hj'
  have hE' : (L : ℝ) ^ 2 * prediction (residual ν ξ (t j)) L ≤ m * θ ^ i * 2 ^ ε := by
    refine hE.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hθ.le hθ'.le hij) hm.le)
      (Real.rpow_le_rpow (by positivity) hratio hε.le) (by positivity) (by positivity))
  have hch := change_multiple (ν := ν) hb h₂ (by omega : 8 * reach ξ ≤ L) hB (t j) (t i)
    fun c => hg c hij
  calc
    _ ≤ m * θ ^ i * 2 ^ ε + 3 * (D * θ ^ i) * B := hch.trans (add_le_add hE' le_rfl)
    _ = θ ^ i * (m * 2 ^ ε + 3 * D * B) := by ring
    _ ≤ e := hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting
end
