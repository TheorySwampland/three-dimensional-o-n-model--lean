module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Joint.Symmetry

/-! # Simultaneous separated readings of a transfer step -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular.Mark

open Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ} {b d : ℕ+}

private theorem periodNeighbourhood_mono {A B : Finset (Flat.Section b d)} (h : A ⊆ B) :
    periodNeighbourhood A ⊆ periodNeighbourhood B := by
  intro i hi
  apply mem_periodNeighbourhood.mpr
  rcases mem_periodNeighbourhood.mp hi with hi | ⟨j, hj | hj⟩
  · exact .inl (h hi)
  · exact .inr ⟨j, .inl (h hj)⟩
  · exact .inr ⟨j, .inr (h hj)⟩

private theorem matrix_mul_off {A B : Finset (Flat.Section b d)}
    {X Y : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ}
    (hX : ∀ {u v}, X u v ≠ 0 → ∀ i ∉ A, u i = v i)
    (hY : ∀ {u v}, Y u v ≠ 0 → ∀ i ∉ B, u i = v i)
    {u v : Flat.Layer n b d} (h : (X * Y : Matrix _ _ ℂ) u v ≠ 0)
    (i : Flat.Section b d) (hiA : i ∉ A) (hiB : i ∉ B) : u i = v i := by
  by_contra huv
  apply h
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hx : X u w = 0
  · exact mul_eq_zero.mpr (.inl hx)
  by_cases hy : Y w v = 0
  · exact mul_eq_zero.mpr (.inr hy)
  exact False.elim (huv ((hX hx i hiA).trans (hY hy i hiB)))

private theorem factor_mul (M N : Mark n b d)
    (h : Disjoint M.support (periodNeighbourhood N.support)) (u v : Flat.Layer n b d) :
    Flat.layer n b d u v * (M.read u v * N.read u v) =
      ((M.X * N.X) * Flat.layer n b d * (N.Y * M.Y) : Matrix _ _ ℂ) u v := by
  let K := Flat.layer n b d
  let V := N.X * K * N.Y
  have hV (i j : Flat.Layer n b d) : V i j = K i j * N.read i j := (N.factor i j).symm
  have hsum : (M.X * V * M.Y : Matrix _ _ ℂ) u v =
      (M.X * K * M.Y : Matrix _ _ ℂ) u v * N.read u v := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases hx : M.X u i = 0
    · simp [hx]
    by_cases hy : M.Y j v = 0
    · simp [hy]
    have hread : N.read i j = N.read u v := N.read_local
      (fun l hl => (M.X_off hx l (fun hs => Finset.disjoint_left.mp h hs hl)).symm)
      (fun l hl => M.Y_off hy l (fun hs => Finset.disjoint_left.mp h hs hl))
    rw [hV, hread]
    ring
  calc
    Flat.layer n b d u v * (M.read u v * N.read u v) =
        (M.X * K * M.Y : Matrix _ _ ℂ) u v * N.read u v := by rw [← mul_assoc, M.factor]
    _ = (M.X * V * M.Y : Matrix _ _ ℂ) u v := hsum.symm
    _ = _ := by simp only [V, K, Matrix.mul_assoc]

/-- Multiply two readings whose supports are separated by more than one lattice step. -/
def mul (M N : Mark n b d)
    (h : Disjoint M.support (periodNeighbourhood N.support)) : Mark n b d where
  support := M.support ∪ N.support
  read := fun u v => M.read u v * N.read u v
  X := M.X * N.X
  Y := N.Y * M.Y
  norm_X := (norm_mul_le _ _).trans
    (by simpa only [one_mul] using mul_le_mul M.norm_X N.norm_X (norm_nonneg _) zero_le_one)
  norm_Y := (norm_mul_le _ _).trans
    (by simpa only [one_mul] using mul_le_mul N.norm_Y M.norm_Y (norm_nonneg _) zero_le_one)
  X_off hi i hiS := by
    exact matrix_mul_off M.X_off N.X_off hi i
      (fun hiM => hiS (Finset.mem_union_left _ hiM)) (fun hiN => hiS (Finset.mem_union_right _ hiN))
  Y_off hi i hiS := by
    exact matrix_mul_off N.Y_off M.Y_off hi i
      (fun hiN => hiS (Finset.mem_union_right _ hiN)) (fun hiM => hiS (Finset.mem_union_left _ hiM))
  read_local hu hv := by
    have hM := periodNeighbourhood_mono (Finset.subset_union_left (s₂ := N.support) (s₁ := M.support))
    have hN := periodNeighbourhood_mono (Finset.subset_union_right (s₁ := M.support) (s₂ := N.support))
    exact congrArg₂ (· * ·)
      (M.read_local (fun i hi => hu i (hM hi)) (fun i hi => hv i (hM hi)))
      (N.read_local (fun i hi => hu i (hN hi)) (fun i hi => hv i (hN hi)))
  factor u v := by exact factor_mul M N h u v

private theorem mem_neighbourhood_biUnion {I : Type*} {S : Finset I}
    {A : I → Finset (Flat.Section b d)} {i : Flat.Section b d}
    (h : i ∈ periodNeighbourhood (S.biUnion A)) : ∃ j ∈ S, i ∈ periodNeighbourhood (A j) := by
  rcases mem_periodNeighbourhood.mp h with hi | ⟨k, hk | hk⟩
  · obtain ⟨j, hj, ha⟩ := Finset.mem_biUnion.mp hi
    exact ⟨j, hj, subset_periodNeighbourhood (A j) ha⟩
  · obtain ⟨j, hj, ha⟩ := Finset.mem_biUnion.mp hk
    exact ⟨j, hj, mem_periodNeighbourhood.mpr (.inr ⟨k, .inl ha⟩)⟩
  · obtain ⟨j, hj, ha⟩ := Finset.mem_biUnion.mp hk
    exact ⟨j, hj, mem_periodNeighbourhood.mpr (.inr ⟨k, .inr ha⟩)⟩

/-- A finite collection of separated readings defines a single reading on the union. -/
theorem exists_product {I : Type*} (S : Finset I) (M : I → Mark n b d)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (M i).support (periodNeighbourhood (M j).support)) :
    ∃ N : Mark n b d, N.support = S.biUnion (fun i => (M i).support) ∧
      ∀ u v, N.read u v = ∏ i ∈ S, (M i).read u v := by
  induction S using Finset.induction_on with
  | empty => exact ⟨one n b d, by simp [one], by simp [one]⟩
  | @insert i S hi ih =>
    obtain ⟨N, hNS, hNr⟩ := ih fun j hj k hk hjk =>
      hsep j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk
    have h : Disjoint (M i).support (periodNeighbourhood N.support) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      rw [hNS] at hb
      obtain ⟨j, hj, hj'⟩ := mem_neighbourhood_biUnion hb
      exact Finset.disjoint_left.mp
        (hsep i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) (ne_of_mem_of_not_mem hj hi).symm)
        ha hj'
    refine ⟨(M i).mul N h, ?_, ?_⟩
    · change (M i).support ∪ N.support = _
      rw [hNS, Finset.biUnion_insert]
    · intro u v
      change (M i).read u v * N.read u v = _
      rw [hNr, Finset.prod_insert hi]

/-- The joint transfer reading has a contraction on each side of the transfer step. -/
theorem finite_factor {I : Type*} (S : Finset I) (M : I → Mark n b d)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      Disjoint (M i).support (periodNeighbourhood (M j).support)) :
    ∃ X Y : Matrix (Flat.Layer n b d) (Flat.Layer n b d) ℂ,
      ‖X‖ ≤ 1 ∧ ‖Y‖ ≤ 1 ∧ ∀ u v,
        Flat.layer n b d u v * (∏ i ∈ S, (M i).read u v) = (X * Flat.layer n b d * Y) u v := by
  obtain ⟨N, _, hN⟩ := exists_product S M hsep
  exact ⟨N.X, N.Y, N.norm_X, N.norm_Y, fun u v => (congrArg _ (hN u v).symm).trans (N.factor u v)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular.Mark
end
