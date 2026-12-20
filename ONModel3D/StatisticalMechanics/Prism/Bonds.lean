module

public import ONModel3D.StatisticalMechanics.Prism.Column
public import ONModel3D.StatisticalMechanics.Prism.Kernel
public import ONModel3D.StatisticalMechanics.LayerChain.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeTranslation

/-! Factorization at a cut between two adjacent levels of a free prism.
See ising-ii/center.md, line 3, and prism/bridge.md, lines 3–8 and 21–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism

open PhaseDiagram PhaseDiagram.Pressure
open PhaseDiagram.XY.Current (internalBonds mem_internal internal_subset)
open scoped InnerProductSpace

variable {N : ℕ+} {k : Fin 3} {B : Finset Site}

def freeWeight (β : ℝ) (D : Finset Site) (σ : SpinConfiguration N) : ℝ :=
  weight β D 0 (fun i => σ i.val)

def rowAt (k : Fin 3) (B : Finset Site) (t : ℤ) (σ : SpinConfiguration N) : Pattern N B :=
  LayerChain.shiftRead B (Pi.single k t) σ

theorem continuous_rowAt (k : Fin 3) (B : Finset Site) (t : ℤ) :
    Continuous (rowAt (N := N) k B t) :=
  LayerChain.continuous_shiftRead B _

theorem continuous_freeWeight (β : ℝ) (D : Finset Site) :
    Continuous (freeWeight (N := N) β D) :=
  (continuous_weight β D 0).comp (continuous_pi fun i => continuous_apply i.val)

theorem freeWeight_pos (β : ℝ) (D : Finset Site) (σ : SpinConfiguration N) :
    0 < freeWeight β D σ := Real.exp_pos _

theorem freeWeight_eq_sum (β : ℝ) (D : Finset Site) (σ : SpinConfiguration N) :
    freeWeight β D σ = Real.exp (β * ∑ e ∈ internalBonds D,
      ⟪(σ e.1).val, (σ (target e)).val⟫_ℝ) := by
  let u := field D 0 (fun i => σ i.val)
  change Real.exp (β * ∑ e ∈ incidentBonds D, ⟪u e.1, u (target e)⟫_ℝ) = _
  apply congrArg Real.exp
  apply congrArg (β * ·)
  rw [← Finset.sum_subset (internal_subset (Λ := D)) (f := fun e => ⟪u e.1, u (target e)⟫_ℝ) ?_]
  · apply Finset.sum_congr rfl
    intro e he
    obtain ⟨hx, hy⟩ := mem_internal.mp he
    simp only [u, field, dite_eq_left hx, dite_eq_left hy]
  · intro e _ he
    by_cases hx : e.1 ∈ D
    · have hy : target e ∉ D := fun hy => he (mem_internal.mpr ⟨hx, hy⟩)
      simp [u, field, hy]
    · simp [u, field, hx]

theorem freeWeight_eq_exp (β : ℝ) (D : Finset Site) (σ : SpinConfiguration N) :
    freeWeight β D σ = Real.exp (β * energy N (internalBonds D) σ) := by
  rw [freeWeight_eq_sum, energy_apply]
  rfl

theorem freeWeight_level (β : ℝ) (k : Fin 3) (B : Finset Site) (t : ℤ)
    (σ : SpinConfiguration N) :
    freeWeight β (level k B t) σ = weight β B 0 (rowAt k B t σ) := by
  let a : Site := Pi.single k t
  have he : movePattern N a B (rowAt k B t σ) = fun i => σ i.val := by
    funext i
    obtain ⟨x, rfl⟩ := (moveIndex a B).surjective i
    rw [movePattern_apply]
    exact congrArg σ (add_comm x.val a)
  rw [← XY.free_weight_move β a, he]
  rfl

private def crossing (k : Fin 3) (B : Finset Site) (t : ℤ) : Finset LatticeBond :=
  B.image (fun x => (x + Pi.single k t, k))

private theorem target_crossing (k : Fin 3) (x : Site) (t : ℤ) :
    target (x + Pi.single k t, k) = x + Pi.single k (t + 1) := by
  simp only [target, Pi.single_add, add_assoc]

private theorem mem_crossing (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (m n : ℕ)
    (e : LatticeBond) :
    e ∈ crossing k B (t + m) ↔ e.1 ∈ column k B t m ∧
      target e ∈ column k B (t + m + 1) n := by
  constructor
  · intro he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    rw [target_crossing]
    constructor
    · exact level_subset_column k B t le_rfl (mem_level.mpr (by simpa using hx))
    · apply mem_column.mpr
      refine ⟨0, Nat.zero_le _, ?_⟩
      rw [Nat.cast_zero, add_zero, mem_level, add_sub_cancel_right]
      exact hx
  · rintro ⟨hl, hu⟩
    obtain ⟨_, hlo, hx⟩ := (mem_column_iff hB).mp hl
    have hhi := ((mem_column_iff hB).mp hu).1
    have hd : e.2 = k := by
      by_contra hne
      have he : target e k = e.1 k := by simp [target, Ne.symm hne]
      omega
    have ht : target e k = e.1 k + 1 := by simp [target, hd]
    have heq : e.1 k = t + m := by omega
    rw [heq] at hx
    exact Finset.mem_image.mpr ⟨_, hx, Prod.ext (sub_add_cancel _ _) hd.symm⟩

private theorem split_sum (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (m n : ℕ)
    (f : LatticeBond → ℝ) :
    (∑ e ∈ internalBonds (column k B t (m + 1 + n)), f e) =
      (∑ e ∈ internalBonds (column k B t m), f e) +
      (∑ x ∈ B, f (x + Pi.single k (t + m), k)) +
      ∑ e ∈ internalBonds (column k B (t + m + 1) n), f e := by
  let A := column k B t m
  let C := column k B (t + m + 1) n
  let E := crossing k B (t + m)
  have hd : Disjoint A C := disjoint_split hB t m n
  have he (e : LatticeBond) : e ∈ E ↔ e.1 ∈ A ∧ target e ∈ C := mem_crossing hB t m n e
  have hsep (e : LatticeBond) (hx : e.1 ∈ C) (hy : target e ∈ A) : False := by
    have hl := ((mem_column_iff hB).mp hx).1
    have hu := ((mem_column_iff hB).mp hy).2.1
    have ht : e.1 k ≤ target e k := by
      simp only [target, Pi.add_apply, Pi.single_apply]
      split <;> omega
    omega
  have hs : internalBonds (A ∪ C) = internalBonds A ∪ E ∪ internalBonds C := by
    ext e
    simp only [mem_internal, Finset.mem_union, he]
    exact ⟨fun h => by
      rcases h with ⟨hx | hx, hy | hy⟩
      · exact .inl (.inl ⟨hx, hy⟩)
      · exact .inl (.inr ⟨hx, hy⟩)
      · exact (hsep e hx hy).elim
      · exact .inr ⟨hx, hy⟩,
      fun h => by
        rcases h with (⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy⟩
        · exact ⟨.inl hx, .inl hy⟩
        · exact ⟨.inl hx, .inr hy⟩
        · exact ⟨.inr hx, .inr hy⟩⟩
  have hl : Disjoint (internalBonds A) E := by
    refine Finset.disjoint_left.mpr fun e ha hb => ?_
    exact Finset.disjoint_left.mp hd (mem_internal.mp ha).2 ((he e).mp hb).2
  have hu : Disjoint (internalBonds A ∪ E) (internalBonds C) := by
    refine Finset.disjoint_left.mpr fun e ha hb => ?_
    apply Finset.disjoint_left.mp hd _ (mem_internal.mp hb).1
    exact (Finset.mem_union.mp ha).elim (fun h => (mem_internal.mp h).1)
      (fun h => ((he e).mp h).1)
  rw [column_split, hs, Finset.sum_union hu, Finset.sum_union hl]
  have hinj : Function.Injective (fun x : Site => (x + Pi.single k (t + m), k)) :=
    fun _ _ h => add_right_cancel (congrArg Prod.fst h)
  unfold E crossing
  rw [Finset.sum_image hinj.injOn]

theorem freeWeight_split (β : ℝ) (hB : ∀ x ∈ B, x k = 0) (t : ℤ) (m n : ℕ)
    (σ : SpinConfiguration N) :
    freeWeight β (column k B t (m + 1 + n)) σ =
      freeWeight β (column k B t m) σ *
      kernel N B β (rowAt k B (t + m) σ) (rowAt k B (t + m + 1) σ) *
      freeWeight β (column k B (t + m + 1) n) σ := by
  rw [freeWeight_eq_sum, split_sum hB, freeWeight_eq_sum, freeWeight_eq_sum, kernel_apply,
    mul_add, mul_add, Real.exp_add, Real.exp_add]
  simp only [target_crossing, rowAt, LayerChain.shiftRead]
  rw [← Finset.sum_coe_sort B]

end QFTModel.ONModel3D.StatisticalMechanics.Prism
end
end
