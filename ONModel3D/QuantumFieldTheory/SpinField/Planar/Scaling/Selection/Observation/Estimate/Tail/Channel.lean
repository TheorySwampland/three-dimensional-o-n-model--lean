module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Partition

/-! To check a shell decomposition it suffices to check the twelve
coordinate channels on a finite set of sites. This includes both
one-cell shifts of the support of the scalar cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail

open Critical Discrete Stress.Fixed
open Construction.Displacement renaming step → unitStep

variable {a : Spacing} {n : ℕ} (P : Partition a) (W : Window n) (x : Fin n → Site)

def cells : Finset Site :=
  let E := (W.finite x).toFinset
  (E ∪ Finset.univ.biUnion (fun i : Fin 3 =>
    E.image (· - unitStep i) ∪ E.image (· + unitStep i))) ∪
    Finset.univ.biUnion (fun j => P.levels.biUnion fun k =>
      (P.shell k).offsets.image (P.anchor k (x j) + ·))

def Coordinate (y : Site) (Y : Channel → ℝ) : Prop :=
  (∑ j, ∑ k ∈ P.levels, P.coefficient W x j k y * Y (P.channel k)) =
      (∑ j, W.χ x y * radial a (W.v x) j y * Y (.inl j)) +
        ∑ j, ∑ i, edge a (W.χ x) (W.v x) i j y * Y (.inr (i, j))

theorem off_cells {y : Site} (hy : y ∉ cells P W x) (Y : Channel → ℝ) :
    Coordinate P W x y Y := by
  have h₀ : W.χ x y = 0 := by
    by_contra h
    exact hy (Finset.mem_union_left _ (Finset.mem_union_left _ ((W.finite x).mem_toFinset.mpr h)))
  have h₁ (i : Fin 3) : W.χ x (y + unitStep i) = 0 := by
    by_contra h
    exact hy (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_, (W.finite x).mem_toFinset.mpr h, add_sub_cancel_right _ _⟩)⟩)))
  have h₂ (i : Fin 3) : W.χ x (y - unitStep i) = 0 := by
    by_contra h
    exact hy (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_, (W.finite x).mem_toFinset.mpr h, sub_add_cancel _ _⟩)⟩)))
  have hc (j) (k) (hk : k ∈ P.levels) : P.coefficient W x j k y = 0 := by
    have hn : y - P.anchor k (x j) ∉ (P.shell k).offsets := by
      intro h
      exact hy (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image.mpr ⟨_, h, by abel⟩⟩⟩))
    simp [Partition.coefficient, hn]
  have he (i j) : edge a (W.χ x) (W.v x) i j y = 0 :=
    edge_zero _ _ _ ((h₁ i).trans h₀.symm) ((h₂ i).trans h₀.symm) j
  simp only [Coordinate, h₀, he, zero_mul, Finset.sum_const_zero, add_zero]
  exact Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k hk => by rw [hc j k hk, zero_mul]

theorem covers_iff :
    P.Covers W x ↔ ∀ y ∈ cells P W x, ∀ c : Channel,
      Coordinate P W x y (fun d => if d = c then 1 else 0) := by
  constructor
  · exact fun h y _ c => h y (fun d => if d = c then 1 else 0)
  intro h y Y
  by_cases hy : y ∈ cells P W x
  · have hu (c : Channel) :
        Coordinate P W x y (fun d => if d = c then 1 else 0) := h y hy c
    let A (j : Fin n) k := P.coefficient W x j k y
    let B (j : Fin 3) := W.χ x y * radial a (W.v x) j y
    let D (j i : Fin 3) := edge a (W.χ x) (W.v x) i j y
    let R (c : Channel) d : ℝ := if d = c then 1 else 0
    have hs {ι : Type} (S : Finset ι) (f : ι → ℝ) (g : ι → Channel) :
        (∑ c, (∑ j ∈ S, f j * R c (g j)) * Y c) = ∑ j ∈ S, f j * Y (g j) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [R]
    have ht {ι κ : Type} (S : Finset ι) (T : Finset κ)
        (f : ι → κ → ℝ) (g : ι → κ → Channel) :
        (∑ c, (∑ j ∈ S, ∑ k ∈ T, f j k * R c (g j k)) * Y c) =
          ∑ j ∈ S, ∑ k ∈ T, f j k * Y (g j k) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa only [Finset.sum_mul] using hs T (f j) (g j)
    refine (ht Finset.univ P.levels A (fun _ => P.channel)).symm.trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hs Finset.univ B Sum.inl)
      (ht Finset.univ Finset.univ D (fun j i => Sum.inr (i, j))))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_mul]
    exact congrArg (· * Y c) (hu c)
  exact off_cells P W x hy Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Tail
end
