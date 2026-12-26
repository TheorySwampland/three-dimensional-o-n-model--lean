module

public import ONModel3D.StatisticalMechanics.Cylinder.Typical.Gap
import Mathlib.Tactic

/-! Decompose the block of side 2k into eight translates of the block of side k. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical

open MeasureTheory Finset
open scoped InnerProductSpace

open PhaseDiagram (PeriodicConfig torusShift)
open PhaseDiagram.Periodic (blockMean)

def cube (k : ℕ) : Finset Site := Fintype.piFinset fun _ : Fin 3 => Ico (0 : ℤ) k

theorem mem_cube {k : ℕ} {x : Site} : x ∈ cube k ↔ ∀ j, 0 ≤ x j ∧ x j < k := by
  simp [cube, Fintype.mem_piFinset]

theorem cube_card (k : ℕ) : (cube k).card = k ^ 3 := by
  simp [cube, Fintype.card_piFinset]

theorem cube_nonempty {k : ℕ} (hk : 0 < k) : (cube k).Nonempty := by
  rw [← card_pos, cube_card]
  positivity

theorem corner {x : Site} (hx : x ∈ cube 2) (j : Fin 3) : x j = 0 ∨ x j = 1 := by
  have := mem_cube.mp hx j
  omega

theorem double_sum {E : Type} [AddCommMonoid E] (f : Site → E) (k : ℕ) :
    ∑ y ∈ cube (2*k), f y = ∑ i ∈ cube 2, ∑ x ∈ cube k, f (k • i + x) := by
  symm
  rw [← sum_product']
  refine sum_bij (fun p _ => k • p.1 + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨i,x⟩ hp
    obtain ⟨hi,hx⟩ := mem_product.mp hp
    change i ∈ cube 2 at hi
    change x ∈ cube k at hx
    apply mem_cube.mpr
    intro j
    have hj := mem_cube.mp hx j
    simp only [Pi.add_apply, Pi.smul_apply]
    simp only [nsmul_eq_mul]
    rcases corner hi j with h | h <;> simp only [h, mul_zero, mul_one] <;> omega
  · rintro ⟨i,x⟩ hp ⟨l,y⟩ hq he
    obtain ⟨hi,hx⟩ := mem_product.mp hp
    change i ∈ cube 2 at hi
    change x ∈ cube k at hx
    obtain ⟨hl,hy⟩ := mem_product.mp hq
    change l ∈ cube 2 at hl
    change y ∈ cube k at hy
    change k • i + x = k • l + y at he
    have hil : i = l := by
      funext j
      have hj := congrFun he j
      simp only [Pi.add_apply, Pi.smul_apply] at hj
      simp only [nsmul_eq_mul] at hj
      have hxj := mem_cube.mp hx j
      have hyj := mem_cube.mp hy j
      rcases corner hi j with hi' | hi' <;> rcases corner hl j with hl' | hl' <;>
        simp only [hi', hl', mul_zero, mul_one] at hj <;> omega
    subst l
    exact Prod.ext rfl (add_left_cancel he)
  · intro y hy
    let i : Site := fun j => if y j < k then 0 else 1
    have hi : i ∈ cube 2 := by
      apply mem_cube.mpr
      intro j
      unfold i
      split <;> norm_num
    have hx : y - k • i ∈ cube k := by
      apply mem_cube.mpr
      intro j
      have hj := mem_cube.mp hy j
      simp only [i, Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul]
      split <;> simp only [mul_zero, mul_one] <;> omega
    exact ⟨(i,y - k • i), mem_product.mpr ⟨hi,hx⟩, add_sub_cancel _ _⟩

theorem block_double {N : ℕ+} {X : Type} [AddCommGroup X] [DecidableEq X]
    {p : Site →+ X} {k : ℕ} (h1 : Set.InjOn p (cube k : Set Site))
    (h2 : Set.InjOn p (cube (2*k) : Set Site)) (σ : PeriodicConfig N X) :
    blockMean ((cube (2*k)).image p) σ = ((cube 2).card : ℝ)⁻¹ •
      ∑ i ∈ cube 2, blockMean ((cube k).image p) (torusShift (p (k • i)) σ) := by
  simp only [blockMean, card_image_of_injOn h1, card_image_of_injOn h2, sum_image h1, sum_image h2,
    double_sum _ k, map_add, torusShift, ← smul_sum, smul_smul, cube_card]
  rw [mul_pow, Nat.cast_mul, mul_inv]


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Typical
end
