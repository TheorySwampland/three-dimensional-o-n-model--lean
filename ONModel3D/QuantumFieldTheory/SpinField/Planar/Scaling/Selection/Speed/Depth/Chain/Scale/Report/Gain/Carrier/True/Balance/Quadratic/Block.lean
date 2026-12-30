module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Piece

/-! A local block sum on the grouped input is exactly the sum of
the corresponding fine cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset
open StatisticalMechanics
open Recovery.Layer.Band.Tree (combine child group grid index_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open scoped Classical

variable {P : Precision} {A : Type} {m s a N n r : ℕ} {v i : Site}
    {f : ∀ r, Word A r → ℝ}

theorem child_room (m s : ℕ) : m+s ≤ combine s m := by
  have h := Nat.le_mul_of_pos_right s (width_pos m)
  unfold combine
  omega

def chunk (m : ℕ) (g : Word A s → ℝ) (x : Word (Word A m) s) :=
  ∑ d : ↥(box m), g (crop (move_inside d.property (child_room m s)) ((group A s m).symm x))

def placed (g : Word A s → ℝ) (N : ℕ) (v : Site) (x : Word A N) :=
  if h : StatisticalMechanics.move v (box s) ⊆ box N then g (crop h x) else 0

theorem placed_bound {g : Word A s → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M)
    (N : ℕ) (v : Site) (x : Word A N) : |placed g N v x| ≤ M := by
  unfold placed
  split
  · exact hg _
  rwa [abs_zero]

theorem chunk_bound (hm : Within P m) (hs : Within P s) (f : ∀ r, Word A r → ℝ)
    (x : Word (Word A m) s) : |chunk m (trimmed P f s) x| ≤ P.H^4 := by
  unfold chunk
  refine P.sum_bound (n := 3) _ ?_ fun _ _ => partial_bound P hs.length f _
  rw [card_univ,Fintype.card_coe]
  exact hm.volume

theorem placed_piece (P : Precision) (f : ∀ r, Word A r → ℝ)
    (h : StatisticalMechanics.move v (box s) ⊆ box N) (x : Word (Word A m) N) :
    placed (chunk m (trimmed P f s)) N v x =
      ∑ d : ↥(box m), cellValue P f s ((group A N m).symm x) (child m v d) := by
  obtain ⟨y,rfl⟩ := (group A N m).surjective x
  rw [placed,dite_eq_left h,chunk,crop_group,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  refine sum_congr rfl fun d _ => ?_
  have hd : StatisticalMechanics.move (child m v d) (box s) ⊆ box (combine N m) := by
    rw [child,← move_twice]
    exact (map_subset_map.mpr (move_inside d.property (child_room m s))).trans (block_place h m)
  rw [cellValue,dite_eq_left hd]
  refine congrArg (trimmed P f s) (funext fun i => congrArg y (Subtype.ext ?_))
  exact (add_assoc (width m • v) d.val i.val).symm

theorem chunk_sum (P : Precision) (f : ∀ r, Word A r → ℝ) (h : a+s ≤ N)
    (x : Word (Word A m) N) :
    (∑ v ∈ box a, placed (chunk m (trimmed P f s)) N v x) =
      ∑ j ∈ box (combine a m), cellValue P f s ((group A N m).symm x) j := by
  let F := cellValue P f s ((group A N m).symm x)
  have he := (grid a m).sum_comp (fun j => F j.val)
  rw [Fintype.sum_prod_type] at he
  rw [← sum_coe_sort (box a),← sum_coe_sort (box (combine a m))]
  refine Eq.trans ?_ he
  exact sum_congr rfl fun v _ => placed_piece P f (move_inside v.property h) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
