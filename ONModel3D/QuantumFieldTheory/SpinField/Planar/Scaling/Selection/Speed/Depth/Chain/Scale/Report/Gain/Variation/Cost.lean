module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound the single-step Taylor remainder and its accumulated cost in a logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open Meet.Taylor (loss loss_nonneg)
open Recovery.Layer.Band
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

def cost (κ : ℝ) (J a N₀ n : ℕ) (d : ℝ) : ℝ :=
  let z := loss κ (box n) * ((1 + (n : ℝ)) ^ a * d)
  120 * z ^ 2 + 12 * d ^ (-(N₀ : ℝ)) * z ^ (2 * J)

private theorem loss_bound (κ : ℝ) (n : ℕ) :
    loss κ (box n) ≤ (2 + 8 * |Real.log κ|) * (1 + (n : ℝ)) ^ 3 := by
  let u := 1 + (n : ℝ)
  have hu : 1 ≤ u := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hc : ((box n).card : ℝ) ≤ 8 * u ^ 3 := by
    rw [box_card, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_two, Nat.cast_one]
    refine (pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (n : ℝ) + 1)
      (show 2 * (n : ℝ) + 1 ≤ 2 * u by dsimp [u]; linarith) 3).trans_eq ?_
    rw [mul_pow]
    norm_num
  unfold loss
  have h₁ : 2 ≤ 2 * u ^ 3 := le_mul_of_one_le_right zero_le_two (one_le_pow₀ hu)
  calc
    _ ≤ 2 * u ^ 3 + (8 * u ^ 3) * |Real.log κ| :=
      add_le_add h₁ (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    _ = _ := by ring

theorem cost_le (κ : ℝ) (J a : ℕ) :
    ∃ C > (0 : ℝ), ∃ b : ℕ, ∀ (N₀ n : ℕ) {d : ℝ}, N₀ + 2 ≤ 2 * J →
      0 < d → d ≤ 1 → cost κ J a N₀ n d ≤ C * (1 + (n : ℝ)) ^ b * d ^ 2 := by
  let c := 2 + 8 * |Real.log κ|
  have hc : 0 < c := by dsimp [c]; positivity
  let b := (a + 3) * (2 * J)
  refine ⟨120 * c ^ 2 + 12 * c ^ (2 * J), by positivity, b, fun N₀ n d hN hd hd' => ?_⟩
  let u := 1 + (n : ℝ)
  have hu : 1 ≤ u := le_add_of_nonneg_right (Nat.cast_nonneg n)
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  let z := loss κ (box n) * (u ^ a * d)
  have hz : 0 ≤ z := mul_nonneg (loss_nonneg κ _) (mul_nonneg (pow_nonneg hu₀ _) hd.le)
  have hzle : z ≤ c * u ^ (a + 3) * d := calc
    _ ≤ (c * u ^ 3) * (u ^ a * d) :=
      mul_le_mul_of_nonneg_right (loss_bound κ n) (mul_nonneg (pow_nonneg hu₀ _) hd.le)
    _ = _ := by rw [pow_add]; ring
  have hzpow (k : ℕ) (hk : k ≤ 2 * J) : z ^ k ≤ c ^ k * u ^ b * d ^ k := calc
    _ ≤ (c * u ^ (a + 3) * d) ^ k := pow_le_pow_left₀ hz hzle k
    _ = c ^ k * u ^ ((a + 3) * k) * d ^ k := by rw [mul_pow, mul_pow, pow_mul u]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hu (Nat.mul_le_mul_left _ hk)) (pow_nonneg hc.le _)) (pow_nonneg hd.le _)
  have hdpow : d ^ (-(N₀ : ℝ)) * d ^ (2 * J) ≤ d ^ 2 := by
    rw [← Real.rpow_natCast d (2 * J), ← Real.rpow_add hd, ← Real.rpow_ofNat d 2]
    have hcast : (N₀ : ℝ) + 2 ≤ ((2 * J : ℕ) : ℝ) := by exact_mod_cast hN
    exact Real.rpow_le_rpow_of_exponent_ge hd hd' (by linarith only [hcast])
  have hzlarge : d ^ (-(N₀ : ℝ)) * z ^ (2 * J) ≤ c ^ (2 * J) * u ^ b * d ^ 2 := calc
    _ ≤ d ^ (-(N₀ : ℝ)) * (c ^ (2 * J) * u ^ b * d ^ (2 * J)) :=
      mul_le_mul_of_nonneg_left (hzpow (2 * J) le_rfl) (Real.rpow_nonneg hd.le _)
    _ = (c ^ (2 * J) * u ^ b) * (d ^ (-(N₀ : ℝ)) * d ^ (2 * J)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdpow (mul_nonneg (pow_nonneg hc.le _) (pow_nonneg hu₀ _))
  change 120 * z ^ 2 + 12 * d ^ (-(N₀ : ℝ)) * z ^ (2 * J) ≤ _
  rw [mul_assoc 12]
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (hzpow 2 (by omega)) (by norm_num))
    (mul_le_mul_of_nonneg_left hzlarge (by norm_num))).trans_eq (by ring)

private theorem log_power (b : ℕ) :
    ∃ K > (0 : ℝ), ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      (1 - Real.log d) ^ (b + 1) * d ^ 2 ≤ K * d ^ (7 / 4 : ℝ) := by
  let m : ℕ := b + 1
  have hm : 0 < (m : ℝ) := by dsimp [m]; positivity
  let e := (1 / 4 : ℝ) / (m : ℝ)
  have he : 0 < e := div_pos (by norm_num) hm
  refine ⟨(1 + e⁻¹) ^ m, by positivity, fun {d} hd hd' => ?_⟩
  have hlog := Real.log_le_rpow_div (inv_nonneg.mpr hd.le) he
  rw [Real.log_inv, Real.inv_rpow hd.le, ← Real.rpow_neg hd.le] at hlog
  have hone : 1 ≤ d ^ (-e) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (neg_nonpos.mpr he.le)
  have hbase : 1 - Real.log d ≤ (1 + e⁻¹) * d ^ (-e) := by
    rw [add_mul, one_mul, mul_comm e⁻¹, ← div_eq_mul_inv]
    exact add_le_add hone hlog
  have hpow : (d ^ (-e)) ^ m = d ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_mul_natCast hd.le, neg_mul, show e * (m : ℝ) = 1 / 4 from
      div_mul_cancel₀ _ hm.ne']
  have hL : 0 ≤ 1 - Real.log d := by linarith only [Real.log_nonpos hd.le hd']
  calc
    (1 - Real.log d) ^ m * d ^ 2 ≤ (((1 + e⁻¹) * d ^ (-e)) ^ m) * d ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL hbase _) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow, hpow, mul_assoc, ← Real.rpow_ofNat d 2, ← Real.rpow_add hd,
        show -(1 / 4 : ℝ) + 2 = 7 / 4 by norm_num]

theorem window_cost (κ : ℝ) (J a r : ℕ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C > (0 : ℝ), ∃ b : ℕ, ∀ (N₀ N s : ℕ) {t d : ℝ}, N₀ + 2 ≤ 2 * J →
      0 ≤ t → 0 < d → d ≤ 1 →
      (s : ℝ) ≤ C₀ * (1 + (N : ℝ) + (1 - Real.log d)) →
      t ≤ C₀ * (1 - Real.log d) →
      t * cost κ J a N₀ (Tree.combine s r) d ≤ C * (1 + (N : ℝ)) ^ b * d ^ (7 / 4 : ℝ) := by
  obtain ⟨C, hC, b, hcost⟩ := cost_le κ J a
  obtain ⟨K, hK, hlog⟩ := log_power b
  let U := (width r : ℝ) * (1 + 2 * C₀)
  have hR : 0 < (width r : ℝ) := by unfold width; positivity
  have hU : 0 < U := mul_pos hR (by positivity)
  refine ⟨C₀ * C * U ^ b * K, by positivity, b, fun N₀ N s t d hN ht hd hd' hs htime => ?_⟩
  let L := 1 - Real.log d
  let A := 1 + (N : ℝ)
  have hL : 1 ≤ L := by dsimp [L]; linarith only [Real.log_nonpos hd.le hd']
  have hA : 1 ≤ A := le_add_of_nonneg_right (Nat.cast_nonneg N)
  have h₁ : A ≤ A * L := le_mul_of_one_le_right (zero_le_one.trans hA) hL
  have h₂ : L ≤ A * L := le_mul_of_one_le_left (zero_le_one.trans hL) hA
  have hAL : A + L ≤ 2 * (A * L) := by linarith only [h₁, h₂]
  have hs' : 1 + (s : ℝ) ≤ (1 + 2 * C₀) * A * L := by
    change (s : ℝ) ≤ C₀ * (A + L) at hs
    have hs' := hs.trans (mul_le_mul_of_nonneg_left hAL hC₀.le)
    have hOne := hA.trans h₁
    nlinarith only [hs', hOne]
  have hwidth : 1 + (Tree.combine s r : ℝ) ≤ (width r : ℝ) * (1 + (s : ℝ)) := by
    have hR' : 1 + (r : ℝ) ≤ (width r : ℝ) := by
      unfold width
      push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) r]
    unfold Tree.combine
    push_cast
    nlinarith only [hR']
  have hcombine : 1 + (Tree.combine s r : ℝ) ≤ U * A * L :=
    hwidth.trans ((mul_le_mul_of_nonneg_left hs' hR.le).trans_eq (by unfold U; ring))
  have hcpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + (Tree.combine s r : ℝ)) hcombine b
  calc
    _ ≤ t * (C * (1 + (Tree.combine s r : ℝ)) ^ b * d ^ 2) :=
      mul_le_mul_of_nonneg_left (hcost N₀ _ hN hd hd') ht
    _ ≤ (C₀ * L) * (C * (U * A * L) ^ b * d ^ 2) :=
      mul_le_mul htime (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcpow hC.le)
        (sq_nonneg _)) (by positivity) (mul_nonneg hC₀.le (zero_le_one.trans hL))
    _ = (C₀ * C * U ^ b * A ^ b) * (L ^ (b + 1) * d ^ 2) := by
      simp only [mul_pow, pow_succ]
      ring
    _ ≤ (C₀ * C * U ^ b * A ^ b) * (K * d ^ (7 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left (hlog hd hd') (mul_nonneg (by positivity)
        (pow_nonneg (zero_le_one.trans hA) _))
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
end
