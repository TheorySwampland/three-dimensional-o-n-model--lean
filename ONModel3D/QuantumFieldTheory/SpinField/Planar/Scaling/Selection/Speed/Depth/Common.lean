module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Geometric
import Mathlib.Tactic.Linarith

/-! A single choice of the outer depth serves every finite comparison
and every visit. The actual depth and graph threshold are the rounded
geometric means used in the letter expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Filter Real
open Meet (PositiveScale window)
open Meet.Weight (actual)
open scoped Topology

/-- The same depth lies inside every eventual local condition. -/
structure Common (l : Filter ℕ) (w D : ℕ → ℝ) : Prop where
  nonneg : ∀ᶠ n in l, 0 ≤ D n
  room : window w =o[l] D
  within : ∀ P : ℕ → Prop, (∀ᶠ n in l, P n) → ∀ᶠ n in l, D n ≤ (reach P n : ℝ)

variable {l : Filter ℕ} {w D : ℕ → ℝ} {K ρ : ℝ}
    (h : Common l w D) (hw : PositiveScale l w)

include h hw

theorem Common.contains {P : ℕ → Prop} (hP : ∀ᶠ n in l, P n) (L : ℝ) :
    ∀ᶠ n in l, L * actual w D n < reach P n := by
  have ha := (Meet.Weight.separation hw h.nonneg h.room).2.2.const_mul_left L
  filter_upwards [ha.bound (half_pos one_pos),h.room.bound one_pos,h.nonneg,hw.large,h.within P hP]
    with n hn ho hd hlarge hp
  rw [Real.norm_of_nonneg hd] at hn
  rw [Real.norm_of_nonneg hd,one_mul] at ho
  have hh := (le_abs_self _).trans hn
  have hz := hlarge.trans ((le_abs_self _).trans ho)
  exact lt_of_lt_of_le (by linarith only [hh,hz] : L * actual w D n < D n) hp

theorem Common.moves {m : ℕ → ℕ} {L : ℝ}
    (hm : ∀ᶠ n in l, (Nat.dist n (m n) : ℝ) ≤ L * actual w D n) : Tendsto m l l := by
  intro U hU
  exact ((h.contains hw (P := fun i => i ∈ U) hU L).and hm).mono fun _ hn =>
    inside (Nat.cast_lt.mp (hn.2.trans_lt hn.1))

theorem Common.growth (hu : Uniform l w K) (hK : 1 ≤ K) (hn : ∀ n, 0 ≤ w n)
    (hρ : 0 < ρ) (L : ℝ) :
    ∀ᶠ n in l, ∀ m, (Nat.dist n m : ℝ) ≤ L * actual w D n →
      w m ≤ K * w n * exp (ρ * Nat.dist n m) ∧ w n ≤ K * w m * exp (ρ * Nat.dist n m) := by
  have ht := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hρ)
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually_ge_atTop K)).exists
  filter_upwards [h.contains hw (hu k) L] with n hi m hm
  exact block hn hK hρ hk hk' (Nat.cast_lt.mp (hm.trans_lt hi))

theorem Common.physical {X : Type*} {Y : ℝ → X} {U : Set X} {s₀ ℓ : ℝ}
    (hℓ : 0 < ℓ) (hg : ∀ᶠ n in l, good Y U s₀ ℓ n) (L : ℕ) :
    ∀ᶠ n in l, ∀ t, |t - time s₀ ℓ n| ≤ ℓ * (L * actual w D n : ℕ) → Y t ∈ U := by
  filter_upwards [h.contains hw hg L] with n hi t ht
  exact time_inside hℓ ((Nat.cast_lt (α := ℝ)).mp (by rw [Nat.cast_mul]; exact hi)) ht

theorem Common.error (hρ : 0 < ρ) (N : ℕ) :
    (fun n => exp (-ρ * (actual w D n : ℝ))) =O[l] fun n => w n ^ N := by
  obtain ⟨h₁,h₂,_⟩ := Meet.Weight.separation hw h.nonneg h.room
  apply hw.exponent N
  filter_upwards [((h₁.trans h₂).const_mul_left (N:ℝ)).bound hρ] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)] at hn
  rw [neg_mul,neg_mul,neg_le_neg_iff]
  exact (le_abs_self _).trans hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
