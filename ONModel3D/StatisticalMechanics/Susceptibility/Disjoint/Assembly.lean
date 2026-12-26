module

public import ONModel3D.StatisticalMechanics.Susceptibility.Disjoint.Comparison
public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Local

/-! Multiply the local charge inequalities and account for the total number
of sites paying the field cost. The patches need not cover the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint

open FixedCenter.Large.Plane

variable {V E I : Type} [Fintype V] [Fintype I] [DecidableEq V]

theorem card_le (S : I → Finset V) (hd : ∀ x y, x ≠ y → _root_.Disjoint (S x) (S y)) :
    ∑ x, (S x).card ≤ Fintype.card V := by
  have h : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint S :=
    fun x _ y _ hxy => hd x y hxy
  rw [← Finset.card_biUnion h]
  exact Finset.card_le_univ _

theorem field_le (S : I → Finset V) (hd : ∀ x y, x ≠ y → _root_.Disjoint (S x) (S y))
    {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    (h ^ 2 / 4 * Real.exp c) ^ Fintype.card I * Real.exp (-(h * Fintype.card V)) ≤
      ∏ x, h ^ 2 / 4 * Real.exp (c - h * (S x).card) := by
  have hn : (∑ x, ((S x).card : ℝ)) ≤ Fintype.card V := by exact_mod_cast card_le S hd
  have he (x : I) : h ^ 2 / 4 * Real.exp (c - h * (S x).card) =
      (h ^ 2 / 4 * Real.exp c) * Real.exp (-(h * (S x).card)) := by
    rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
  rw [Finset.prod_congr rfl (fun x _ => he x), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, Real.exp_le_exp]
  exact neg_le_neg (mul_le_mul_of_nonneg_left hn hh)

variable [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → V} {α : E → ℝ} {R : ℕ}
  (P : I → Board.Patch u v α R)
  (hd : ∀ x y, x ≠ y → _root_.Disjoint (P x).sites (P y).sites)
  {J : E → ℝ} {h : ℝ}

include hd in
theorem lower_of_local (hJ : ∀ e, 0 ≤ J e) (hh : 0 ≤ h) (t : ℝ) (σ : V → Spin N)
    (hl : ∀ x, (h ^ 2 / 4) * Real.exp (|t| * R - h * (P x).sites.card) * (P x).read i j J σ ≤
      localRatio i j u v (Board.restrict u v J (P x).sites)
        (fun z => if z ∈ (P x).sites then h else 0) (fun e => t * α e) σ) :
    ((h ^ 2 / 4) * Real.exp (|t| * R)) ^ Fintype.card I * Real.exp (-(h * Fintype.card V)) *
      (∏ x, (P x).read i j J σ) ≤ localRatio i j u v J (fun _ => h) (fun e => t * α e) σ := by
  have hr (x : I) := (P x).nonneg hJ i j σ
  refine le_trans ?_ (comparison i j u v σ (fun x => (P x).sites) hd hJ hh _)
  refine le_trans (mul_le_mul_of_nonneg_right (field_le (fun x => (P x).sites) hd hh _)
    (Finset.prod_nonneg fun x _ => hr x)) ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun x _ => mul_nonneg (by positivity) (hr x)) (fun x _ => hl x)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint
end
