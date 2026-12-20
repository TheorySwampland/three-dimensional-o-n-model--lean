module

public import ONModel3D.StatisticalMechanics.Directional.Channel
public import ONModel3D.StatisticalMechanics.Directional.Iteration
public import ONModel3D.StatisticalMechanics.Directional.Tail
import Mathlib.Tactic.Linarith

/-! A deterministic envelope for the oscillations produced by changing
exterior edge endpoints. The factor 18 accounts for up to six edges
and the unrestricted first step. See ising-ii/random.md, lines 106–112. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β)

abbrev Record := Site → M.Letter

def draw (x : SpinConfiguration N) (i : Site) : M.Letter → ℝ := M.prob (x i)

def coeff (z : M.Record) (i j : Site) := M.bond (z i) (z j)

def price (B S : Finset Site) (z : M.Record) :=
  18 * ∑ i ∈ rim B, impact (M.coeff z) S B i

theorem coeff_nonneg (hb : 0 ≤ β) (z : M.Record) (i j : Site) : 0 ≤ M.coeff z i j :=
  M.bond_nonneg hb _ _

theorem price_nonneg (hb : 0 ≤ β) (B S : Finset Site) (z : M.Record) : 0 ≤ M.price B S z :=
  mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ => impact_nonneg (M.coeff_nonneg hb _) _ _ _)

theorem price_depends (B S : Finset Site) : DependsOn (M.price B S) (B : Set Site) := by
  intro v w h
  refine congrArg (18 * ·) (Finset.sum_congr rfl fun i _ => ?_)
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun n _ => ?_
  exact route_depends M.bond y n B i h

theorem path_mean (hb : 0 ≤ β) (x : SpinConfiguration N) (B S : Finset Site)
    (z : M.Record) :
    avg (M.draw x) B z (M.price B S) ≤
      18 * ∑ y ∈ S, 6 * (5*M.rate)^(depth B y - 1) / (1 - 5*M.rate) := by
  let T (i : Site) (v : M.Record) := impact (M.coeff v) S B i
  have h (i : Site) (hi : i ∈ rim B) :
      avg (M.draw x) B z (T i) ≤
        ∑ y ∈ S, ∑ n ∈ Finset.range B.card, M.rate^n * count y n B i :=
    impact_le (M.draw x) M.bond (fun j a => (M.prob_pos (x j) a).le)
      (fun j => M.prob_sum (x j)) (M.rate_nonneg hb)
      (fun j k => M.mean_bond_le hb (x j) (x k)) S B
      (mem_rim.mp hi).1 (Finset.Subset.refl B) z
  change avg (M.draw x) B z (fun v => 18 * ∑ i ∈ rim B, T i v) ≤ _
  rw [avg_scale,avg_sum _ _ _ _ T]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum h).trans ?_) (by norm_num)
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun y _ => count_tail (M.rate_nonneg hb) M.rate_lt B y

theorem price_mean (hb : 0 ≤ β) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (x : SpinConfiguration N) (B S : Finset Site) (z : M.Record),
      avg (M.draw x) B z (M.price B S) ≤
        C * ∑ y ∈ S, Real.exp (-c * (depth B y:ℝ)) := by
  obtain ⟨c,hc,h⟩ := exists_exp_geometric
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (M.rate_nonneg hb)) M.rate_lt
  have hr := sub_pos.mpr M.rate_lt
  refine ⟨18 * (6 * Real.exp c / (1-5*M.rate)), c, by positivity, hc, ?_⟩
  intro x B S z
  refine (M.path_mean hb x B S z).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [div_mul_eq_mul_div,mul_assoc]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((h _).trans ?_)
    (by norm_num)) hr.le
  rw [← Real.exp_add,Real.exp_le_exp]
  have hx : (depth B y:ℝ) ≤ ((depth B y - 1 : ℕ):ℝ) + 1 := by
    exact_mod_cast (show depth B y ≤ depth B y - 1 + 1 by omega)
  linarith only [mul_le_mul_of_nonneg_left hx hc.le]

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
