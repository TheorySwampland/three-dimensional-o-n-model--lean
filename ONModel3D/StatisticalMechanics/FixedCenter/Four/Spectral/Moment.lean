module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Input
import Mathlib.Tactic

/-! Dyadic summation of the fourth-power tail of a bounded reading. This
retains the two powers of the cutoff needed for atypical magnetizations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Record (lattice readings continuous_dyadicAction)
open Precise (Config History posterior record)
open Variance (Tame)
variable {β s h p C D ε : ℝ} {k R : ℕ}
local notation "Λ" => DyadicTorus k
local notation "V" => (Fintype.card (DyadicTorus k) : ℝ)

open Domination (block cell card_cube Carried size_sq exists_cube_weight block_full)
open Compare (continuous_coordinate abs_coordinate_le response)

open Filter
open Upper (probability slack)
open scoped Topology
variable {u α L : ℝ}

open Variance (chance chance_mono chance_add chance_const_mul tame_test tame_const)
open Upper (tail atypical)
variable {B r M q : ℝ}

variable [DecidableEq T] {H : Config T N → ℝ}
  {X : Rank.Outcome T N}

def hit (r x : ℝ) := if r ≤ |x| then (1:ℝ) else 0
def outside (r x : ℝ) := if r ≤ |x| then x^2 else 0

omit [Fintype T] [DecidableEq T] in
theorem tame_hit (hX : ∀ ω, Tame (X ω)) (r : ℝ) (ω) :
    Tame (fun σ => hit r (X ω σ)) :=
  tame_test (measurableSet_le measurable_const (hX ω).1.abs)

omit [Fintype T] [DecidableEq T] in
theorem tame_outside (hX : ∀ ω, Tame (X ω)) (r : ℝ) (ω) :
    Tame (fun σ => outside r (X ω σ)) := by
  have h := Precise.tame_mul (tame_hit hX r ω) (hX ω).sq
  simpa only [hit, outside, ite_mul, one_mul, zero_mul] using h

theorem chance_sum {f : I → Rank.Outcome T N} (hH : Continuous H) (hf : ∀ i ω, Tame (f i ω)) :
    chance p H (fun ω σ => ∑ i, f i ω σ) = ∑ i, chance p H (f i) := by
  simp only [chance, Precise.mean_sum hH _ (fun i => hf i _), Finset.mul_sum]
  rw [Finset.sum_comm]

theorem outside_step (r x : ℝ) :
    outside r x ≤ 4*r^2*hit r x + outside (2*r) x := by
  unfold outside hit
  split_ifs with h h' h'
  · rw [mul_one]
    exact le_add_of_nonneg_left (by positivity)
  · have hc := pow_le_pow_left₀ (abs_nonneg _) (not_le.mp h').le 2
    rw [sq_abs] at hc
    linarith
  · simp only [mul_zero, zero_add, sq_nonneg]
  simp

theorem second_tail (hp : 0 ≤ p) (hp' : p ≤ 1) (hH : Continuous H)
    (hX : ∀ ω, Tame (X ω)) (hx : ∀ ω σ, |X ω σ| ≤ 2)
    (hB : 0 ≤ B) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : ∀ t ∈ Set.Icc r 1, chance p H (fun ω σ => hit t (X ω σ)) ≤ B/t^4) :
    chance p H (fun ω σ => outside r (X ω σ)) ≤ 16*B/r^2 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/r) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ hr] at hn
  induction n generalizing r with
  | zero =>
    rw [pow_zero, one_mul] at hn
    exact (hn.not_ge hr').elim
  | succ n ih =>
    have hb := tame_hit hX r
    have hf := tame_outside hX r
    by_cases h : 1 ≤ 2*r
    · have hs (ω σ) : outside r (X ω σ) ≤ 16*r^2*hit r (X ω σ) := by
        unfold outside hit
        split
        · have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hx ω σ) 2
          rw [sq_abs] at h₂
          nlinarith
        exact (mul_zero _).ge
      have hu := chance_mono hp hp' hH hf (fun ω => (hb ω).const_mul _) hs
      rw [chance_const_mul] at hu
      refine hu.trans ((mul_le_mul_of_nonneg_left (ht r ⟨le_rfl,hr'⟩) (by positivity)).trans_eq ?_)
      field_simp
    have ha : 0 < 2*r := by positivity
    have hu := chance_mono hp hp' hH hf (fun ω =>
      ((hb ω).const_mul (4*r^2)).add (tame_outside hX (2*r) ω))
      (fun ω σ => outside_step r (X ω σ))
    rw [chance_add hH (fun ω => (hb ω).const_mul _) (tame_outside hX (2*r)), chance_const_mul] at hu
    have hn' : 1 < 2^n * (2*r) := by rw [pow_succ, mul_assoc] at hn; exact hn
    have hv := ih ha (not_le.mp h).le (fun t ht' => ht t
      ⟨(by linarith only [hr] : r ≤ 2*r).trans ht'.1, ht'.2⟩) hn'
    refine hu.trans ((add_le_add (mul_le_mul_of_nonneg_left (ht r ⟨le_rfl,hr'⟩)
      (by positivity)) hv).trans ?_)
    field_simp
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
