module

public import NonGaussianQFT.Current.Pairing
public import NonGaussianQFT.Current.Expansion
import Mathlib.Tactic

/-! The switching identities of center/column.md (3), with the mass
normalized by two vacuum partition functions. This does not require a
positive source mass and includes repeated labels. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open Finset ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (g : Graph V E)

abbrev Double (E : Type) := State E × State E

def two (i k : V) : ℝ := g.corr univ i k

def four (i k j o : V) : ℝ :=
  g.Z univ (pair i k + pair j o) / g.Z univ 0

def mass (j o : V) (z : Double E) : ℝ :=
  g.mass univ (pair j o) z.1 * g.mass univ 0 z.2 / g.Z univ 0 ^ 2

def link (i k : V) (z : Double E) : ℝ :=
  if k ∈ g.root i z.1 z.2 then 1 else 0

theorem mass_nonneg (j o : V) (z : Double E) : 0 ≤ mass g j o z :=
  div_nonneg (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) (sq_nonneg _)

theorem link_le_one (i k : V) (z : Double E) : link g i k z ≤ 1 := by
  unfold link
  split <;> norm_num

theorem link_mul_le (j i k : V) (z : Double E) :
    link g j i z * link g j k z ≤ link g i k z := by
  have he (hi : i ∈ g.root j z.1 z.2) (hk : k ∈ g.root j z.1 z.2) : k ∈ g.root i z.1 z.2 :=
    g.mem_cluster.mpr ((g.mem_cluster.mp hi).symm.trans (g.mem_cluster.mp hk))
  unfold link
  split_ifs <;> norm_num
  tauto

theorem sum_mass (j o : V) : ∑ z, mass g j o z = two g j o := by
  rw [two, Graph.corr, Fintype.sum_prod_type]
  simp only [mass, ← sum_div]
  have h := g.two_const_one univ (pair j o) 0
  simp only [Graph.two, mul_one] at h
  rw [h, sq]
  exact mul_div_mul_right _ _ (g.Z_pos _).ne'

theorem sum_link (j o i : V) :
    ∑ z, mass g j o z * link g j i z = two g j i * two g i o := by
  rw [Fintype.sum_prod_type]
  simp only [mass, link, div_mul_eq_mul_div, ← sum_div]
  rw [show (∑ n, ∑ m, g.mass univ (pair j o) n * g.mass univ 0 m *
      (if i ∈ g.root j n m then 1 else 0)) = _ from g.one_visit univ j o i]
  rw [two, two, Graph.corr, Graph.corr, div_mul_div_comm, sq]

theorem sum_cross (j o i k : V) :
    ∑ z, mass g j o z * link g i k z = two g i k * four g i k j o := by
  have he := (g.two_pair univ i k (pair i k + pair j o) (fun _ => 1)).trans
    (g.two_const_one univ _ _)
  rw [← add_assoc, pair_add_self, zero_add] at he
  rw [Fintype.sum_prod_type]
  simp only [mass, link, div_mul_eq_mul_div, ← sum_div]
  rw [show (∑ n, ∑ m, g.mass univ (pair j o) n * g.mass univ 0 m *
      (if k ∈ g.root i n m then 1 else 0)) = _ from he]
  rw [two, four, Graph.corr, div_mul_div_comm, sq]

theorem two_nonneg (i k : V) : 0 ≤ two g i k := g.corr_nonneg _ _ _

theorem two_comm (i k : V) : two g i k = two g k i := by
  rw [two, two, Graph.corr, Graph.corr, ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.pair_comm]

theorem two_trans (i j k : V) : two g i j * two g j k ≤ two g i k := by
  rw [← sum_link, ← sum_mass]
  exact sum_le_sum fun z _ => mul_le_of_le_one_right (mass_nonneg _ _ _ z) (link_le_one _ _ _ z)

theorem two_le_one (i k : V) : two g i k ≤ 1 := by
  have he := two_trans g i k i
  rw [two_comm g k i, show two g i i = 1 by rw [two, Graph.corr, pair_self,
    div_self (g.Z_pos _).ne']] at he
  nlinarith only [he, sq_nonneg (two g i k - 1)]

theorem four_le (i k j o : V) : four g i k j o ≤
    two g i k * two g j o + two g i j * two g k o + two g i o * two g k j := by
  have hn : 0 ≤ g.joinedMass univ i k j o := by
    refine sum_nonneg fun n _ => sum_nonneg fun m _ => mul_nonneg
      (mul_nonneg (g.mass_nonneg _ _ _) (g.mass_nonneg _ _ _)) ?_
    dsimp only
    split <;> norm_num
  have hd : 0 ≤ g.deficit univ i k j o := by
    rw [g.deficit_eq]
    exact mul_nonneg zero_le_two hn
  rw [Graph.deficit, sub_nonneg] at hd
  simp only [four, two, Graph.corr, div_mul_div_comm, ← add_div]
  rw [← mul_div_mul_right (g.Z univ (pair i k + pair j o)) (g.Z univ 0) (g.Z_pos univ).ne']
  exact div_le_div_of_nonneg_right hd (mul_self_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
