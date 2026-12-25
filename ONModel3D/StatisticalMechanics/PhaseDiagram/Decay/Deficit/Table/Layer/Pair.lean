module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Rank.Result

/-! The partners of the nine directions among the contracted rows of a layer,
positive/rankgraph.md (1) and (3). The rows are read up to a sign of every
coordinate of every cluster, as in a table with mirrored vertices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer

open Module Position MeasureTheory
open scoped Finset

variable {V W m : Type}

/-- The rows of the partners as rows on the coordinates, with the factor `s` in every
coordinate. For a reflection `s` has the values `1` and `-1`. -/
def reflect (s : W → Fin 3 → ℝ) : (W → Fin 3 → ℝ) →ₗ[ℝ] (W × Fin 3 → ℝ) where
  toFun u q := s q.1 q.2 * u q.1 q.2
  map_add' u v := by ext q; simp [mul_add]
  map_smul' a u := by ext q; simp [mul_left_comm]

theorem reflect_injective {s : W → Fin 3 → ℝ} (hs : ∀ q a, s q a ≠ 0) :
    Function.Injective (reflect s) := fun u v h => by
  ext q a
  exact mul_left_cancel₀ (hs q a) (congrFun h (q, a))

/-- The rank of the partners bounds every space of rows which contains them up to a reflection. -/
theorem choice_rank_le [Fintype W] {B H : Finset W} (X : Rank.Choice B H) {s : W → Fin 3 → ℝ}
    (hs : ∀ q a, s q a ≠ 0) (D : Submodule ℝ (W × Fin 3 → ℝ)) (hD : ∀ r ∈ X.rows, reflect s r ∈ D) :
    (2 + 1/200) * (#B : ℝ) + (1 + 1/10) * (#H : ℝ) ≤ finrank ℝ D := by
  classical
  refine (Rank.rank_pair X).trans (Nat.cast_le.mpr ?_)
  rw [(Submodule.equivMapOfInjective (reflect s) (reflect_injective hs) _).finrank_eq]
  refine Submodule.finrank_mono ?_
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨r, hr, rfl⟩
  exact hD r hr

variable [Fintype V]

/-- The clusters `B` and `H` at the scale `w` have their partners among the contracted rows of size
at most `w'`, up to a reflection of coordinates. The sign of a single row is free. -/
def Paired (P : Set V) (ℓ : m → V × Fin 3 → ℤ) (c : m → ℝ) (x : V × Fin 3 → ℤ) (w w' : ℝ)
    (B H : Finset (Cluster P x w)) : Prop :=
  ∃ (X : Rank.Choice B H) (s : Cluster P x w → Fin 3 → ℝ), (∀ q a, s q a ≠ 0) ∧ ∀ r ∈ X.rows,
    reflect s r ∈ Submodule.span ℝ (push (cluster P x w) '' (linear ℓ '' {k | |value ℓ c x k| ≤ w'}))

/-- rankgraph.md (1) for the contracted rows of a position table. -/
theorem paired_rank {P : Set V} {ℓ : m → V × Fin 3 → ℤ} {c : m → ℝ} {x : V × Fin 3 → ℤ} {w w' : ℝ}
    {B H : Finset (Cluster P x w)} (h : Paired P ℓ c x w w' B H) :
    (2 + 1/200) * (#B : ℝ) + (1 + 1/10) * (#H : ℝ) ≤ contractedRank P ℓ c x w w' := by
  obtain ⟨X, s, hs, hr⟩ := h
  exact choice_rank_le X hs _ hr

/-- rankgraph.md (3) with the partners of every layer. -/
theorem layer_charge_paired [DecidableEq V] {P : Set V} {ℓ : m → V × Fin 3 → ℤ} {c : m → ℝ}
    (hT : HasDifference P ℓ c) (x : V × Fin 3 → ℤ) {M R ρ ε : ℝ} {e J : ℕ}
    (hM : 1 < M) (hR : 1 ≤ R) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (hε0 : 0 ≤ ε) (hε : ε ≤ 1/10^6)
    (he : 1 ≤ e) (he' : e ≤ 11) (B H : ∀ j, Finset (Cluster P x (lower M j)))
    (hJ : ∀ j ∈ Finset.Icc 1 J, upper M R ε e j ≤ R)
    (hX : ∀ j ∈ Finset.Icc 1 J, Paired P ℓ c x (lower M j) (upper M R ε e j) (B j) (H j)) :
    Real.log M * ∑ j ∈ Finset.Icc 1 J, (2 * ρ * (contraction P x (lower M j) +
        large P x (lower M j) + #(B j) + 2 * ((contraction P x (upper M R ε e j) : ℝ) -
          contraction P x (lower M j))) + ρ * #(H j)) +
        2 * ε * ∫ w in (1:ℝ)..R, (contraction P x w : ℝ) / w ≤
      (1 - 1/10^4) * energy ℓ c R x + 100 * Fintype.card V * Real.log M :=
  layer_charge_table hT x hM hR hρ0 hρ hε0 hε he he' (fun j => #(B j)) (fun j => #(H j)) hJ
    fun j hj => paired_rank (hX j hj)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer
end
