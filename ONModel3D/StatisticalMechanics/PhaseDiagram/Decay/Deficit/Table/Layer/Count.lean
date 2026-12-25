module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Cluster
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Numbers of large and of unstable clusters, positive/rankgraph.md, the layer
costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer

open scoped Finset

variable {V A B : Type}


theorem sum_fiber [Fintype A] [Fintype B] [DecidableEq B] (f : A → B) :
    ∑ b, #{a | f a = b} = Fintype.card A :=
  (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

/-- Fibres of more than `m` points cost `m` contractions each. -/
theorem large_fiber_le [Fintype A] [Fintype B] [DecidableEq B] {f : A → B}
    (hf : Function.Surjective f) (m : ℕ) :
    m * #{b | m + 1 ≤ #{a | f a = b}} + Fintype.card B ≤ Fintype.card A := by
  have h1 : m * #{b | m + 1 ≤ #{a | f a = b}} + Fintype.card B =
      ∑ b, ((if m + 1 ≤ #{a | f a = b} then m else 0) + 1) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    simp
  rw [h1, ← sum_fiber f]
  refine Finset.sum_le_sum fun b _ => ?_
  have : 0 < #{a | f a = b} := by
    obtain ⟨a, ha⟩ := hf b
    exact Finset.card_pos.mpr ⟨a, by simpa using ha⟩
  split_ifs <;> omega

/-- Points which share their fibre are at most twice the number of contractions. -/
theorem shared_fiber_le [Fintype A] [Fintype B] [DecidableEq B] {f : A → B}
    (hf : Function.Surjective f) :
    #{a | 2 ≤ #{a' | f a' = f a}} + 2 * Fintype.card B ≤ 2 * Fintype.card A := by
  have h1 : #{a | 2 ≤ #{a' | f a' = f a}} =
      ∑ b, if 2 ≤ #{a | f a = b} then #{a | f a = b} else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.filter_filter]
    split_ifs with h
    · congr 1; ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun ha => ⟨by rw [ha]; exact h, ha⟩⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro a - ⟨h', rfl⟩
      exact h h'
  have h2 : 2 * Fintype.card B = ∑ _b : B, 2 := by simp [mul_comm]
  rw [h1, h2, ← Finset.sum_add_distrib, ← sum_fiber f, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have : 0 < #{a | f a = b} := by
    obtain ⟨a, ha⟩ := hf b
    exact Finset.card_pos.mpr ⟨a, by simpa using ha⟩
  split_ifs <;> omega

variable [Fintype V] (P : Set V) (x : V × Fin 3 → ℤ)

/-- The number of contractions at the scale `w`. -/
def contraction (w : ℝ) : ℕ := Fintype.card V - Fintype.card (Cluster P x w)

theorem contraction_add (w : ℝ) :
    contraction P x w + Fintype.card (Cluster P x w) = Fintype.card V :=
  Nat.sub_add_cancel (Fintype.card_le_of_surjective _ (cluster_surjective P x w))

omit [Fintype V] in
theorem Step.mono {P : Set V} {x : V × Fin 3 → ℤ} {w w' : ℝ} (h : w ≤ w') {i j : V}
    (hs : Step P x w i j) : Step P x w' i j := ⟨hs.1, hs.2.1, fun a => (hs.2.2 a).trans h⟩

/-- A cluster at a small scale goes into a cluster at a larger scale. -/
def merge {w w' : ℝ} (h : w ≤ w') : Cluster P x w → Cluster P x w' :=
  Quot.map id fun _ _ => Step.mono h

omit [Fintype V] in
theorem merge_surjective {w w' : ℝ} (h : w ≤ w') : Function.Surjective (merge P x h) := by
  intro q
  obtain ⟨i, rfl⟩ := cluster_surjective P x w' q
  exact ⟨cluster P x w i, rfl⟩

theorem contraction_mono : Monotone (contraction P x) := fun _ _ h =>
  Nat.sub_le_sub_left (Fintype.card_le_of_surjective _ (merge_surjective P x h)) _

open scoped Classical in
/-- The number of clusters with at least four vertices. -/
def large (w : ℝ) : ℕ := #{q : Cluster P x w | 4 ≤ #{i | cluster P x w i = q}}

theorem large_le (w : ℝ) : 3 * large P x w ≤ contraction P x w := by
  classical
  have h : 3 * large P x w + Fintype.card (Cluster P x w) ≤ Fintype.card V := by
    unfold large
    convert large_fiber_le (cluster_surjective P x w) 3
  have h2 := contraction_add P x w
  omega

/-- A cluster is stable when nothing is added to it up to the larger scale. -/
def Stable {w w' : ℝ} (h : w ≤ w') (q : Cluster P x w) : Prop :=
  ∀ q', merge P x h q' = merge P x h q → q' = q

open scoped Classical in
theorem unstable_le {w w' : ℝ} (h : w ≤ w') :
    #{q | ¬ Stable P x h q} ≤ 2 * (contraction P x w' - contraction P x w) := by
  have h1 := shared_fiber_le (merge_surjective P x h)
  have h2 := contraction_add P x w
  have h3 := contraction_add P x w'
  have hsub : #{q | ¬ Stable P x h q} ≤ #{q | 2 ≤ #{q' | merge P x h q' = merge P x h q}} := by
    refine Finset.card_le_card fun q hq => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Stable, not_forall] at hq ⊢
    obtain ⟨q', hq', hne⟩ := hq
    exact Finset.one_lt_card.mpr ⟨q', by simpa using hq', q, by simp, hne⟩
  omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer
end
