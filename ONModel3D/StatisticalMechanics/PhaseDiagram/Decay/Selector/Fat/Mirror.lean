module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat.Meet

/-! The reflection of the places of the marks, and the permutations with one cycle among the
neutral ones, decay-vanish.md, section five. -/

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle (mem_wheels
  mem_movers)

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat

open Finset
open Tube (gap dist)
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {g q : ℕ} {x y : Cell}

theorem mirror_apply (x : Cell) (k : Fin 3) : mirror x k = if k = 0 then -1 - x k else x k := by
  rw [mirror, Function.update_apply]
  split_ifs with h
  · rw [h]
  · rfl

theorem mirror_mirror (x : Cell) : mirror (mirror x) = x := by
  funext k
  rw [mirror_apply, mirror_apply]
  split_ifs <;> ring

theorem gap_mirror (x y : Cell) : gap (mirror x) (mirror y) = gap x y := by
  have h : (x 0 - y 0).natAbs = (y 0 - x 0).natAbs := by omega
  simp [gap, mirror_apply, h]

theorem mirror_tube (h : y ∈ tube g q x) : mirror y ∈ tube g q (mirror x) := by
  rw [mem_tube] at h ⊢
  intro k
  rw [mirror_apply, mirror_apply]
  split_ifs
  · have hm : (0 : ℤ) < extent g q k := by exact_mod_cast extent_pos g q k
    have h1 (a : ℤ) : (-1 - a) / (extent g q k : ℤ) = -1 - a / (extent g q k : ℤ) := by
      have h2 := Int.emod_add_mul_ediv a (extent g q k)
      have h3 := Int.emod_nonneg a hm.ne'
      have h4 := Int.emod_lt_of_pos a hm
      rw [Int.ediv_eq_iff_of_pos hm]
      constructor <;> nlinarith
    rw [h1, h1, h k]
  · exact h k

omit [Fintype V] in
theorem apart_mirror {z : V → Cell} : Apart (fun v => mirror (z v)) ↔ Apart z := by
  simp only [Apart, gap_mirror]

theorem colour_mirror (z : V → Cell) : colour g (fun v => mirror (z v)) = colour g z := by
  have h : dist (side g) (fun v => mirror (z v)) = dist (side g) z := by
    funext a b
    change side g * ((gap (mirror (z a)) (mirror (z b)) : ℕ) : ℝ) = side g * ((gap (z a) (z b) : ℕ) : ℝ)
    rw [gap_mirror]
  rw [colour, colour, h]

theorem spots_mirror {w : V → ℕ} {r : V} {z : V → Cell} (h : z ∈ spots g w r x) :
    (fun v => mirror (z v)) ∈ spots g w r (mirror x) := by
  rw [mem_spots] at h ⊢
  exact ⟨by rw [h.1], fun v hv => mirror_tube (h.2 v hv)⟩

/-- The sum over the mirrored places. -/
theorem sum_mirror {M : Type*} [AddCommMonoid M] {w : V → ℕ} {r : V} (f : (V → Cell) → M) :
    ∑ z ∈ spots g w r x, f (fun v => mirror (z v)) = ∑ z ∈ spots g w r (mirror x), f z := by
  refine sum_nbij' (fun z v => mirror (z v)) (fun z v => mirror (z v)) (fun z hz => spots_mirror hz)
    (fun z hz => ?_) (fun z _ => ?_) (fun z _ => ?_) fun _ _ => rfl
  · have := spots_mirror hz
    rwa [mirror_mirror] at this
  · funext v; exact mirror_mirror _
  · funext v; exact mirror_mirror _

/-- A permutation with one cycle joins all marks. -/
theorem wheel_same {U : Type} [Fintype U] {σ : Equiv.Perm U} :
    σ ∈ cycles U ↔ ∀ u v, σ.SameCycle u v := by
  rw [cycles, mem_wheels]
  constructor
  · rintro ⟨_, h⟩ u v
    exact h.2 (mem_coe.mpr (mem_univ u)) (mem_coe.mpr (mem_univ v))
  · intro h
    refine ⟨mem_movers.mpr fun v hv => absurd (mem_univ v) hv, ?_, fun u _ v _ => h u v⟩
    simp

theorem closed_same {U : Type} [Fintype U] {σ : Equiv.Perm U} {A : Finset U}
    (hA : ∀ v ∈ A, σ v ∈ A) {u v : U} (h : σ.SameCycle u v) (hu : u ∈ A) : v ∈ A := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hA _ (ih ⟨n, by rw [zpow_natCast]⟩)

/-- A permutation with one cycle moves every mark. -/
theorem wheel_one {U : Type} [Fintype U] [Nontrivial U] {σ : Equiv.Perm U}
    (hσ : σ ∈ cycles U) : turns σ = 1 ∧ ∀ v, σ v ≠ v := by
  have h1 := wheel_same.mp hσ
  have h2 (v : U) : σ v ≠ v := by
    obtain ⟨w, hw⟩ := exists_ne v
    exact fun h => hw ((h1 v w).apply_eq_self_iff.mp h |> fun h' => by
      have := (h1 v w).eq_of_left h
      exact this.symm)
  obtain ⟨v⟩ : Nonempty U := inferInstance
  have h3 : σ.IsCycle := ⟨v, h2 v, fun w _ => h1 v w⟩
  exact ⟨by rw [turns, h3.cycleFactorsFinset_eq_singleton, card_singleton], h2⟩

/-- The cycles through all marks are neutral when the total charge vanishes. -/
theorem wheel_neutral {U : Type} [Fintype U] [Nontrivial U] {c : U → ZMod 3} (hc : ∑ u, c u = 0)
    {σ : Equiv.Perm U} (hσ : σ ∈ cycles U) : σ ∈ neutral c := by
  refine mem_filter.mpr ⟨mem_univ _, (wheel_one hσ).2, fun A hA => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · rfl
  · have : A = univ := eq_univ_iff_forall.mpr fun v => closed_same hA (wheel_same.mp hσ u v) hu
    rw [this, hc]

/-- The neutral permutations with several cycles. -/
def mixed {U : Type} [Fintype U] (c : U → ZMod 3) : Finset (Equiv.Perm U) := neutral c \ cycles U

theorem mixed_mem {U : Type} [Fintype U] {c : U → ZMod 3} {σ : Equiv.Perm U} (h : σ ∈ mixed c) :
    (∀ v, σ v ≠ v) ∧ Quiet σ c ∧ ¬ ∀ u v, σ.SameCycle u v := by
  obtain ⟨h1, h2⟩ := mem_sdiff.mp h
  obtain ⟨-, h3, h4⟩ := mem_filter.mp h1
  exact ⟨h3, h4, fun h => h2 (wheel_same.mpr h)⟩

/-- The mean as the circles through all marks and the others. -/
theorem mean_split {U : Type} [Fintype U] [Nontrivial U] {c : U → ZMod 3} (hc : ∑ u, c u = 0)
    (m : (U → Cell) → Equiv.Perm U → ℝ) (z : U → Cell) :
    mean m z c - 3 / 2 * circle m z = ∑ σ ∈ mixed c, (3 / 2) ^ turns σ * m z σ := by
  have hsub : cycles U ⊆ neutral c := fun σ hσ => wheel_neutral hc hσ
  rw [mean, mixed, ← sum_sdiff hsub, circle, mul_sum, add_sub_assoc, ← sum_sub_distrib,
    sum_eq_zero (s := cycles U), add_zero]
  intro σ hσ
  rw [(wheel_one hσ).1, pow_one, sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Fat
end
