module

public import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Definition
import Mathlib.Tactic

/-! The sum of squared phases is small relative to the squared frequency
in the inner cube. Elsewhere it is bounded uniformly in the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor

open Shape (Frequency Box height height_pos width_pos)
open Stiffness.Slab (lift)
open Expansion (angle mode mode_le)

variable {L : ℕ+} {M : ℕ} [NeZero M]

abbrev period (M : ℕ) [NeZero M] (L : ℕ+) : ℕ+ :=
  ⟨M*L.val, Nat.mul_pos (NeZero.pos M) L.pos⟩

def radius (x : Box L M) : ℝ :=
  Displacement.separation (L := period M L) (b := L) (d := L) x

def cost (k : Frequency) (x : Box L M) := (∑ i, (angle L M k x i)^2)/2

def factor : ℝ := 3 * (2*Real.pi)^2

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem cost_nonneg (k : Frequency) (x : Box L M) : 0 ≤ cost k x := by
  unfold cost
  positivity

private theorem lift_le (x : Box L M) (i : Fin 3) : |(lift x i : ℝ)| ≤ radius x := by
  have he (j : ℤ) : (j.natAbs : ℝ) = |(j : ℝ)| := by
    rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
  simp only [radius, Displacement.separation, Nat.cast_max, he]
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  exact (le_max_right _ _).trans (le_max_right _ _)

private theorem radius_le (x : Box L M) : radius x ≤ (M:ℝ) * L.val := by
  have hz {n : ℕ} [NeZero n] (i : ZMod n) (hn : n ≤ M*L.val) :
      i.valMinAbs.natAbs ≤ M*L.val :=
    (ZMod.natAbs_valMinAbs_le _).trans ((Nat.div_le_self ..).trans hn)
  have hm := Nat.le_mul_of_pos_left L.val (NeZero.pos M)
  rw [radius, ← Nat.cast_mul]
  exact Nat.cast_le.mpr (max_le (hz x.1 le_rfl) (max_le (hz x.2.1 hm) (hz x.2.2 hm)))

theorem mode_sq_le (k : Frequency) (i : Fin 3) : mode M k i ^ 2 ≤ height k ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (mode_le i k) _

private theorem cost_le (k : Frequency) (x : Box L M) {s : ℝ}
    (hs : radius x ≤ s * L.val) :
    cost k x ≤ factor * height k ^ 2 * s^2 := by
  have hl := width_pos L
  have hk := height_pos k
  have ha (i : Fin 3) : |angle L M k x i| ≤ 2*Real.pi * height k * s := by
    rw [angle, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi/(L.val:ℝ))]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (mode_le i k) (by positivity))
      ((lift_le x i).trans hs) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hb (i : Fin 3) : angle L M k x i ^ 2 ≤ (2*Real.pi * height k * s)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha i) _
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  unfold cost factor
  push_cast at ht
  linarith only [ht, sq_nonneg (2*Real.pi * height k * s)]

theorem coarse (k : Frequency) (x : Box L M) :
    cost k x ≤ factor * height k ^ 2 * (M:ℝ)^2 :=
  cost_le k x (radius_le x)

theorem fine (k : Frequency) (x : Box L M) {d : ℝ}
    (hx : radius x ≤ (L.val:ℝ)^(1-d/4)) :
    cost k x ≤ factor * height k ^ 2 * (L.val:ℝ)^(-d/2) := by
  have hl := width_pos L
  rw [show 1-d/4 = -d/4+1 by ring, Real.rpow_add hl, Real.rpow_one] at hx
  refine (cost_le k x hx).trans_eq ?_
  rw [← Real.rpow_mul_natCast hl.le, show -d/4 * ↑(2:ℕ) = -d/2 by push_cast; ring]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Taylor
end
