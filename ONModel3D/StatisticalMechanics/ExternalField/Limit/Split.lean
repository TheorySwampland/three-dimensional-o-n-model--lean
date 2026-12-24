module

public import ONModel3D.StatisticalMechanics.ExternalField.Limit.Basic
public import ONModel3D.StatisticalMechanics.FiniteDLR

/-! The bond energy of a free region after one site is inserted. The
new spin interacts with the vector sum of its neighbours in the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {Λ T : Finset Site} {p : Site}

/-- The unit step along one lattice direction. -/
abbrev hop (k : Fin 3) : Site := Pi.single k 1

theorem hop_ne (k : Fin 3) : hop k ≠ 0 := by simp [hop]

/-- The bond energy of a vector field on the lattice, read at one region. -/
def bond (Λ : Finset Site) (f : Site → SpinSpace N) : ℝ :=
  ∑ b ∈ incidentBonds Λ, ⟪f b.1, f (b.1 + hop b.2)⟫_ℝ

theorem bond_eq_sum {f : Site → SpinSpace N} (hf : ∀ x ∉ Λ, f x = 0) (hT : Λ ⊆ T) :
    bond Λ f = ∑ x ∈ T, ∑ k : Fin 3, ⟪f x, f (x + hop k)⟫_ℝ := by
  have h1 : bond Λ f = ∑ b ∈ Λ ×ˢ (Finset.univ : Finset (Fin 3)), ⟪f b.1, f (b.1 + hop b.2)⟫_ℝ := by
    refine (Finset.sum_subset Finset.subset_union_left fun b _ hb => ?_).symm
    have hx : b.1 ∉ Λ := fun h => hb (Finset.mem_product.mpr ⟨h, Finset.mem_univ _⟩)
    rw [hf _ hx, inner_zero_left]
  rw [h1, Finset.sum_product]
  refine Finset.sum_subset hT fun x _ hx => Finset.sum_eq_zero fun k _ => ?_
  rw [hf _ hx, inner_zero_left]

/-- The sum of the spins adjacent to `p`. -/
def near (p : Site) (f : Site → SpinSpace N) : SpinSpace N :=
  ∑ k : Fin 3, (f (p + hop k) + f (p - hop k))

private theorem inner_if (u v : SpinSpace N) (c : Prop) [Decidable c] :
    ⟪u, if c then v else 0⟫_ℝ = if c then ⟪v, u⟫_ℝ else 0 := by
  split
  · exact real_inner_comm _ _
  · exact inner_zero_right _

theorem bond_add_point {f : Site → SpinSpace N} (hf : ∀ x ∉ Λ, f x = 0)
    (v : SpinSpace N) :
    bond (insert p Λ) (fun x => f x + if x = p then v else 0) =
      bond Λ f + ⟪v, near p f⟫_ℝ := by
  have hg (x) (hx : x ∉ insert p Λ) : f x + (if x = p then v else 0) = 0 := by
    rw [Finset.mem_insert, not_or] at hx
    rw [hf x hx.2, ite_eq_right hx.1, add_zero]
  rw [bond_eq_sum hg (Finset.Subset.refl _), bond_eq_sum hf (Finset.subset_insert p Λ)]
  rw [Finset.sum_comm, Finset.sum_comm (s := insert p Λ), near, inner_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∑ x ∈ insert p Λ, ⟪f x, if x + hop k = p then v else 0⟫_ℝ = ⟪v, f (p - hop k)⟫_ℝ := by
    simp only [← eq_sub_iff_add_eq, inner_if, Finset.sum_ite_eq']
    by_cases hx : p - hop k ∈ insert p Λ
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx, hf _ fun h => hx (Finset.mem_insert_of_mem h), inner_zero_right]
  have h2 : ∑ x ∈ insert p Λ, ⟪if x = p then v else 0, f (x + hop k)⟫_ℝ = ⟪v, f (p + hop k)⟫_ℝ := by
    simp only [real_inner_comm, inner_if, Finset.sum_ite_eq', Finset.mem_insert_self, ite_true]
  have h3 (x : Site) : ⟪if x = p then v else 0, if x + hop k = p then v else 0⟫_ℝ = 0 := by
    by_cases hx : x = p
    · have hk : x + hop k ≠ p := by
        rw [hx]
        exact fun h => hop_ne k (left_eq_add.mp h.symm)
      rw [ite_eq_right hk, inner_zero_right]
    · rw [ite_eq_right hx, inner_zero_left]
  simp only [inner_add_left, inner_add_right, h3, add_zero, Finset.sum_add_distrib, h1, h2]
  ring

/-- Forget the inserted site. -/
def rest (p : Site) (Λ : Finset Site) (η : Pattern N (insert p Λ)) : Pattern N Λ :=
  fun x => η ⟨x.val, Finset.mem_insert_of_mem x.property⟩

/-- The spin at the inserted site. -/
def tip (p : Site) (Λ : Finset Site) (η : Pattern N (insert p Λ)) : Spin N :=
  η ⟨p, Finset.mem_insert_self p Λ⟩

theorem field_insert (hp : p ∉ Λ) (η : Pattern N (insert p Λ)) (x : Site) :
    field (insert p Λ) 0 η x = field Λ 0 (rest p Λ η) x +
      if x = p then (tip p Λ η).val else 0 := by
  by_cases hx : x = p
  · subst hx
    simp [field, hp, tip]
  · by_cases hy : x ∈ Λ <;> simp [field, hx, hy, rest]

theorem bond_insert (hp : p ∉ Λ) (η : Pattern N (insert p Λ)) :
    bond (insert p Λ) (field (insert p Λ) 0 η) =
      bond Λ (field Λ 0 (rest p Λ η)) +
        ⟪(tip p Λ η).val, near p (field Λ 0 (rest p Λ η))⟫_ℝ := by
  rw [funext (field_insert hp η)]
  exact bond_add_point (fun x hx => by simp [field, hx]) _

theorem source_insert (hp : p ∉ Λ) (w A : Profile N) (η : Pattern N (insert p Λ)) :
    source (insert p Λ) w A η = source Λ w A (rest p Λ η) +
      ∑ j, (w p j * (tip p Λ η).val j - A p j * ((tip p Λ η).val j)^2) := by
  let G (x : Site) (s : SpinSpace N) := ∑ j, (w x j * s j - A x j * (s j)^2)
  have h1 (T : Finset Site) (ξ : Pattern N T) :
      source T w A ξ = ∑ x ∈ T, G x (field T 0 ξ x) := by
    rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun x _ => by simp [G, field]
  rw [h1, h1, Finset.sum_insert hp, add_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x hx => ?_) ?_
  · have hx' : x ≠ p := fun h => hp (h ▸ hx)
    rw [field_insert hp, ite_eq_right hx', add_zero]
  · simp [G, field, tip]

theorem action_insert (β : ℝ) (hp : p ∉ Λ) (w A : Profile N) (η : Pattern N (insert p Λ)) :
    action β (insert p Λ) w A η = action β Λ w A (rest p Λ η) +
      β * ⟪(tip p Λ η).val, near p (field Λ 0 (rest p Λ η))⟫_ℝ +
      ∑ j, (w p j * (tip p Λ η).val j - A p j * ((tip p Λ η).val j)^2) := by
  have h1 := bond_insert hp η
  unfold bond at h1
  rw [action, h1, source_insert hp, action]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Limit
end
