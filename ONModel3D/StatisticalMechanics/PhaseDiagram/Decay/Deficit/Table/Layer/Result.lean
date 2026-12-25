module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Charge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Count
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position.Result

/-! The layer costs of a position table, positive/rankgraph.md (3). The rank of
the small rows is the rank gained inside the clusters and the rank of the rows
contracted to the clusters; the rank integral pays for all layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer

open Module Position MeasureTheory
open scoped Finset

variable {V m : Type} [Fintype V]


/-- The table contains all coordinate differences of the vertices in `P`. -/
def HasDifference [DecidableEq V] (P : Set V) (ℓ : m → V × Fin 3 → ℤ) (c : m → ℝ) : Prop :=
  ∀ i ∈ P, ∀ j ∈ P, ∀ a, ∃ k, c k = 0 ∧
    linear ℓ k = (Pi.single (i, a) 1 - Pi.single (j, a) 1 : V × Fin 3 → ℝ)

/-- The rank of the rows of size at most `w'` after the contraction of the clusters at `w`. -/
def contractedRank (P : Set V) (ℓ : m → V × Fin 3 → ℤ) (c : m → ℝ) (x : V × Fin 3 → ℤ)
    (w w' : ℝ) : ℕ :=
  finrank ℝ (Submodule.span ℝ (push (cluster P x w) '' (linear ℓ '' {k | |value ℓ c x k| ≤ w'})))

theorem value_eq (ℓ : m → V × Fin 3 → ℤ) (c : m → ℝ) (x : V × Fin 3 → ℤ) (k : m) :
    value ℓ c x k = ∑ p, linear ℓ k p * x p + c k := by
  simp [value, linear]

variable [DecidableEq V] {P : Set V} {ℓ : m → V × Fin 3 → ℤ} {c : m → ℝ}

theorem difference_mem (hT : HasDifference P ℓ c) (x : V × Fin 3 → ℤ) {w w' : ℝ} (h : w ≤ w')
    {i j : V} (hij : cluster P x w i = cluster P x w j) (a : Fin 3) :
    (Pi.single (i, a) 1 - Pi.single (j, a) 1 : V × Fin 3 → ℝ) ∈
      Submodule.span ℝ (linear ℓ '' {k | |value ℓ c x k| ≤ w'}) := by
  have hg : Relation.EqvGen (Step P x w) i j := Quot.eqvGen_exact hij
  clear hij
  induction hg with
  | rel i j hs =>
    obtain ⟨k, hc, hk⟩ := hT i hs.1 j hs.2.1 a
    refine Submodule.subset_span ⟨k, ?_, hk⟩
    have hv : value ℓ c x k = x (i, a) - x (j, a) := by
      rw [value_eq, hk, hc]
      simp [Pi.single_apply, sub_mul, Finset.sum_sub_distrib]
    simpa only [Set.mem_ofPred_eq, hv] using (hs.2.2 a).trans h
  | refl i => simp
  | symm i j _ ih => simpa using Submodule.neg_mem _ ih
  | trans i j k _ _ h1 h2 => simpa using Submodule.add_mem _ h1 h2

/-- The differences inside the clusters and the contracted rows are independent. -/
theorem contracted_rank (hT : HasDifference P ℓ c) (x : V × Fin 3 → ℤ) {w w' : ℝ} (h : w ≤ w') :
    3 * contraction P x w + contractedRank P ℓ c x w w' = rankAt ℓ c x w' := by
  have hD := ker_push_le (cluster_surjective P x w) _ fun i j a hij => difference_mem hT x h hij a
  have h1 := finrank_push_add (cluster_surjective P x w) _ hD
  rw [Submodule.map_span] at h1
  have h2 := contraction_add P x w
  unfold contractedRank rankAt
  omega

/-- rankgraph.md (3) for a position table: `b j` clusters and `h j` single vertices of the layer
`j` whose partners give the contracted rows the rank of rankgraph.md (1). -/
theorem layer_charge_table (hT : HasDifference P ℓ c) (x : V × Fin 3 → ℤ) {M R ρ ε : ℝ} {e J : ℕ}
    (hM : 1 < M) (hR : 1 ≤ R) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/10^6)
    (he : 1 ≤ e) (he' : e ≤ 11) (b h : ℕ → ℕ) (hJ : ∀ j ∈ Finset.Icc 1 J, upper M R ε e j ≤ R)
    (hrank : ∀ j ∈ Finset.Icc 1 J, (2 + 1/200) * (b j : ℝ) + (1 + 1/10) * h j ≤
      contractedRank P ℓ c x (lower M j) (upper M R ε e j)) :
    Real.log M * ∑ j ∈ Finset.Icc 1 J, (2 * ρ * (contraction P x (lower M j) +
        large P x (lower M j) + b j + 2 * ((contraction P x (upper M R ε e j) : ℝ) -
          contraction P x (lower M j))) + ρ * h j) +
        2 * ε * ∫ w in (1:ℝ)..R, (contraction P x w : ℝ) / w ≤
      (1 - 1/10^4) * energy ℓ c R x + 100 * Fintype.card V * Real.log M := by
  refine layer_charge (r := fun w => (rankAt ℓ c x w : ℝ)) (c := fun w => (contraction P x w : ℝ))
    (g := fun j => (large P x (lower M j) : ℝ)) (b := fun j => (b j : ℝ)) (h := fun j => (h j : ℝ))
    hM hR hρ0 hρ hε0 hε he he'
    (fun _ _ hw => Nat.cast_le.mpr (rankAt_mono ℓ c x hw))
    (fun _ _ hw => Nat.cast_le.mpr (contraction_mono P x hw)) (fun _ => Nat.cast_nonneg _) (fun w => ?_)
    (fun w => ?_) (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _) hJ (fun j _ => ?_)
    fun j hj => ?_
  · have := contracted_rank hT x (le_refl w)
    exact_mod_cast (by omega : 3 * contraction P x w ≤ rankAt ℓ c x w)
  · have := rankAt_le ℓ c x w
    rw [Fintype.card_prod, Fintype.card_fin] at this
    exact_mod_cast (by omega : rankAt ℓ c x w ≤ 3 * Fintype.card V)
  · exact_mod_cast large_le P x (lower M j)
  · have hj1 := (Finset.mem_Icc.mp hj).1
    have ht : 0 < Real.log M := Real.log_pos hM
    have hroom := layer_room hM hR hε0 (by linarith [(by norm_num : (1:ℝ)/10^6 < 1)]) he (hJ j hj)
    have hle : lower M j ≤ upper M R ε e j := by
      rw [lower_eq hM hj1, upper_eq hM hR]
      refine Real.exp_le_exp.mpr ?_
      have h1 : 0 ≤ (e:ℝ) * Real.log M := by positivity
      have h2 : 0 ≤ ε * (Real.log R - j * Real.log M) := mul_nonneg hε0 (by linarith)
      linarith
    have h1 : (3 * contraction P x (lower M j) + contractedRank P ℓ c x (lower M j) (upper M R ε e j) : ℝ) =
        rankAt ℓ c x (upper M R ε e j) := by exact_mod_cast contracted_rank hT x hle
    rw [← h1]
    linarith [hrank j hj]

/-- The costs of all layers are paid by the sum over the positions, rankgraph.md (2) and (3). -/
theorem layer_sum {K : ℝ} (hK : 1 ≤ K) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (V m : Type) [Fintype V] [Fintype m] (ℓ : m → V × Fin 3 → ℤ) (c : m → ℝ)
      (o : V × Fin 3 → ℤ) (M R : ℝ), 1 < M → 1 ≤ R → ∀ (X : Finset (V × Fin 3 → ℤ)),
      (∀ x ∈ X, ∀ i, |(x i : ℝ) - o i| ≤ K * R) → ∀ Φ : (V × Fin 3 → ℤ) → ℝ,
      (∀ x ∈ X, Φ x ≤ (1 - 1/10^4) * energy ℓ c R x + 100 * Fintype.card V * Real.log M) →
        ∑ x ∈ X, Real.exp (Φ x) ≤ M ^ (100 * Fintype.card V) *
          ((C * (1 + Fintype.card m)) ^ (3 * Fintype.card V) * R ^ (3 * Fintype.card V)) := by
  obtain ⟨C, hC, h⟩ := position_sum (α := 1 - 1/10^4) (by norm_num) (by norm_num) hK
  refine ⟨C, hC, fun V m _ _ ℓ c o M R hM hR X hX Φ hΦ => ?_⟩
  have h1 := h (V × Fin 3) m ℓ c o R hR X hX
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm (Fintype.card V) 3] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => (Real.exp_le_exp.mpr (hΦ x hx)).trans (le_of_eq ?_)
  rw [Real.exp_add, mul_comm]
  congr 1
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
  push_cast; ring_nf

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer
end
