module

public import ONModel3D.StatisticalMechanics.Cylinder.Selected.Injective
import Mathlib.Tactic

/-! A periodic nonnegative function summed in a cube of radius three
times the short side costs at most eight cubed copies of its total sum. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread

open Finset
open High (Torus)
open Selected (Size)
open Typical (cube cube_card double_sum mem_cube)

variable {L a b d : ℕ+} {P : ℕ}

private theorem double_cover {X : Type} [AddCommGroup X] {p : Site →+ X}
    {F : X → ℝ} {n : ℕ} {B : ℝ}
    (h : ∀ x, (∑ z ∈ cube n, F (x + p z)) ≤ B) :
    ∀ x, (∑ z ∈ cube (2*n), F (x + p z)) ≤ 8 * B := by
  intro x
  rw [double_sum (fun z => F (x + p z))]
  simp only [map_add,← add_assoc]
  refine (sum_le_sum (s := cube 2) fun i _ => h (x + p (n • i))).trans_eq ?_
  norm_num [cube_card]

theorem cover (hs : Size P L a b d) (F : Torus a b d → ℝ) (hn : ∀ x, 0 ≤ F x)
    (x : Torus a b d) :
    (∑ z ∈ box (3*L.val), F (x + High.box a b d z)) ≤ 512 * ∑ y, F y := by
  let p := High.box a b d
  have small (y : Torus a b d) : (∑ z ∈ cube L.val, F (y + p z)) ≤ ∑ w, F w := by
    have hi : Set.InjOn (fun z => y + p z) (cube L.val : Set Site) :=
      fun _ hu _ hv he => Selected.cube_inj hs le_rfl hu hv (add_left_cancel he)
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hn w
  let v : Site := fun _ => 3 * (L.val : ℤ)
  have hsub : (box (3*L.val)).map (Equiv.addLeft v).toEmbedding ⊆
      cube (2*(2*(2*L.val))) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    refine mem_cube.mpr fun j => ?_
    change 0 ≤ v j + z j ∧ v j + z j < _
    have hj := (PhaseDiagram.Pressure.box_mem_iff _ _).mp hz j
    have := L.pos
    dsimp only [v]
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f := fun z => F (x - p v + p z))
    hsub fun _ _ _ => hn _
  rw [sum_map] at h
  simp only [Equiv.coe_toEmbedding,Equiv.coe_addLeft,map_add,← add_assoc,sub_add_cancel] at h
  exact h.trans ((double_cover (double_cover (double_cover small)) (x - p v)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spread
