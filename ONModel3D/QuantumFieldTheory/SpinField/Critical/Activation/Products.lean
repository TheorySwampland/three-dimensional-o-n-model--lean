module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Pair

/-! All partial products of a fixed list of affine factors.
Subsets of slots permit repetitions at a site and arbitrary orders
of insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped ENNReal NNReal Topology
open Charge
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {T : Type} {k : ℕ}

def small (k : ℕ) : ℝ := (1/2)^k

def large (k : ℕ) : ℝ := (3/2)^k

theorem small_pos (k : ℕ) : 0 < small k := by unfold small; positivity

theorem large_pos (k : ℕ) : 0 < large k := by unfold large; positivity

def partialWeight (p : Fin k → Leg T i j) (A : Finset (Fin k)) : Weight T i j :=
  ∏ t ∈ A, (p t).weight

def fullWeight (p : Fin k → Leg T i j) : Weight T i j := partialWeight p Finset.univ

theorem admissible_partial (p : Fin k → Leg T i j) (A : Finset (Fin k)) :
    IsChargeWeight i j (partialWeight p A) := admissible_prod _ _ fun _ _ => Leg.admissible _

theorem admissible_full (p : Fin k → Leg T i j) :
    IsChargeWeight i j (fullWeight p) := admissible_partial p _

theorem partialWeight_empty (p : Fin k → Leg T i j) : partialWeight p ∅ = 1 :=
  Finset.prod_empty

theorem partialWeight_insert (p : Fin k → Leg T i j)
    {A : Finset (Fin k)} {t : Fin k} (ht : t ∉ A) :
    partialWeight p (insert t A) = partialWeight p A * (p t).weight :=
  (Finset.prod_insert ht).trans (mul_comm _ _)

variable [Fintype T]

theorem projected_partial (p : Fin k → Leg T i j) (A : Finset (Fin k)) (u : T → Disc i j) :
    small k ≤ projected (partialWeight p A) u ∧ projected (partialWeight p A) u ≤ large k := by
  rw [partialWeight,projected_prod]
  have ha : A.card ≤ k := (Finset.card_le_univ A).trans_eq (Fintype.card_fin _)
  have hb (t : Fin k) :
      1/2 ≤ projected (p t).weight u ∧ projected (p t).weight u ≤ 3/2 := by
    rw [Leg.projected_weight]
    exact (p t).affine_bounds _ (u (p t).pos).property
  constructor
  · refine le_trans ?_ (Finset.prod_le_prod₀ (s := A)
      (f := fun _ => (1/2 : ℝ)) (fun _ _ => by norm_num) (fun t _ => (hb t).1))
    rw [Finset.prod_const,small]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ha
  · refine (Finset.prod_le_prod₀ (s := A) (g := fun _ => (3/2 : ℝ))
      (fun t _ => (by norm_num : (0:ℝ) ≤ 1/2).trans (hb t).1)
      (fun t _ => (hb t).2)).trans ?_
    rw [Finset.prod_const,large]
    exact pow_le_pow_right₀ (by norm_num) ha

theorem projected_double (p r : Fin k → Leg T i j) (A B : Finset (Fin k)) (u : T → Disc i j) :
    small k ^ 2 ≤ projected (partialWeight p A * partialWeight r B) u ∧
      projected (partialWeight p A * partialWeight r B) u ≤ large k ^ 2 := by
  have ha := projected_partial p A u
  have hb := projected_partial r B u
  rw [projected_mul,sq,sq]
  exact ⟨mul_le_mul ha.1 hb.1 (small_pos _).le ((small_pos _).le.trans ha.1),
    mul_le_mul ha.2 hb.2 ((small_pos _).le.trans hb.1) (large_pos _).le⟩

theorem multiplier_partial (p : Fin k → Leg T i j) (A : Finset (Fin k)) (η : PeriodicConfig N T) :
    multiplier (partialWeight p A) η = ∏ t ∈ A, (p t).value η := by
  simp only [partialWeight,multiplier_prod,Leg.multiplier_weight]

theorem multiplier_full (p : Fin k → Leg T i j) (η : PeriodicConfig N T) :
    multiplier (fullWeight p) η = ∏ t, (p t).value η := multiplier_partial p _ η

theorem full_bounds (p : Fin k → Leg T i j) (η : PeriodicConfig N T) :
    small k ≤ multiplier (fullWeight p) η ∧ multiplier (fullWeight p) η ≤ large k :=
  projected_partial p Finset.univ (fun t => spinProj i j (η t))

theorem avg_full_bounds [AddCommGroup T] (β : ℝ) (q : Site →+ T) {g : Weight T i j}
    (hg : IsChargeWeight i j g) (p : Fin k → Leg T i j) :
    small k ≤ avg β q g (multiplier (fullWeight p)) ∧
      avg β q g (multiplier (fullWeight p)) ≤ large k :=
  avg_bounds β q hg (continuous_multiplier (admissible_full p)) (full_bounds p)

theorem telescope {ι : Type} [DecidableEq ι] (S : Finset ι)
    (F : Finset ι → ℝ) (B : ι → ℝ)
    (h : ∀ A ⊆ S, ∀ x ∈ S, x ∉ A → |F (insert x A) - F A| ≤ B x) :
    |F S - F ∅| ≤ ∑ x ∈ S, B x := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have hs := Finset.subset_insert x S
    rw [Finset.sum_insert hx]
    exact (abs_sub_le _ (F S) _).trans (add_le_add
      (h S hs x (Finset.mem_insert_self ..) hx)
      (ih fun A hA y hy => h A (hA.trans hs) y (hs hy)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
end
