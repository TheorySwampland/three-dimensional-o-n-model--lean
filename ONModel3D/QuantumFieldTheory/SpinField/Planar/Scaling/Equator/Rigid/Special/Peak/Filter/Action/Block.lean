module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Ladder
import Mathlib.Tactic.Abel

/-! Pass graded operators on the algebraic sum of energies to
bounded blocks on the full Hilbert space, preserving adjoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Action

open Cone (bracket bracket_apply)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : H →L[ℂ] H} {x y : H} {d e : ℝ}

/-- One translation direction, before projecting its input. -/
structure Pair (K : H →L[ℂ] H) where
  up : Module.End ℂ H
  down : Module.End ℂ H
  grade : ∀ {d x}, x ∈ layer K d → up x ∈ layer K (d+1)
  lower : ∀ {d x}, x ∈ layer K d → down x ∈ layer K (d-1)
  pair : ∀ {d x y}, x ∈ layer K d → y ∈ layer K (d+1) → ⟪up x,y⟫_ℂ = ⟪x,down y⟫_ℂ
  diag : ∀ {d x}, x ∈ layer K d → bracket down up x = (2*d:ℝ) • x

structure Compatible (A B : Pair K) : Prop where
  commute : ∀ {d x}, x ∈ layer K d → A.up (B.up x) = B.up (A.up x)
  mixed : ∀ {d x}, x ∈ layer K d → bracket A.down B.up x + bracket B.down A.up x = 0

omit [CompleteSpace H] in
theorem Compatible.symm {A B : Pair K} (h : Compatible A B) : Compatible B A where
  commute hx := (h.commute hx).symm
  mixed hx := (add_comm _ _).trans (h.mixed hx)

def block (hs : Levels K) (d : ℝ) (U : Module.End ℂ H) : H →L[ℂ] H :=
  (Cone.bounded_sublevel hs U d).choose.comp (part K d)

theorem block_apply (hs : Levels K) (d : ℝ) (U : Module.End ℂ H) (x : H) :
    block hs d U x = U (part K d x) :=
  (Cone.bounded_sublevel hs U d).choose_spec _ (layer_le_sublevel le_rfl (part_mem K d x))

theorem block_self (hs : Levels K) (U : Module.End ℂ H) (hx : x ∈ layer K d) :
    block hs d U x = U x := by rw [block_apply,part_self hx]

theorem Pair.adjoint (A : Pair K) (hs : Levels K) (d : ℝ) :
    block hs d A.down = (block hs (d-1) A.up).adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have hy := part_mem K (d-1) y
  have hx := part_mem K d x
  have hx' : part K d x ∈ layer K (d-1+1) := by rwa [sub_add_cancel]
  have hu : A.up (part K (d-1) y) ∈ layer K d := by
    simpa only [sub_add_cancel] using A.grade hy
  rw [ContinuousLinearMap.adjoint_inner_right, block_apply, block_apply,
    ← part_inner (A.lower hx) y, ← inner_part hu x, A.pair hy hx']

/-- Three compatible directions with the same grading. -/
def assemble (hs : Levels K) (P : Fin 3 → Pair K)
    (hc : ∀ i j, i ≠ j → Compatible (P i) (P j)) : Ladder (layer K) where
  P d i := block hs d (P i).up
  K d i := block hs d (P i).down
  grade hx i := by rw [block_self hs _ hx]; exact (P i).grade hx
  lower hx i := by rw [block_self hs _ hx]; exact (P i).lower hx
  adjoint d i := (P i).adjoint hs d
  commute hx i j := by
    by_cases h : i = j
    · rw [h]
    rw [block_self hs _ hx, block_self hs _ hx,block_self hs _ ((P j).grade hx),
      block_self hs _ ((P i).grade hx)]
    exact (hc i j h).commute hx
  diag hx i := by
    rw [block_self hs _ hx,block_self hs _ hx,block_self hs _ ((P i).grade hx),
      block_self hs _ ((P i).lower hx)]
    exact sub_eq_iff_eq_add'.mp ((P i).diag hx)
  mixed hx i j hij := by
    rw [block_self hs _ hx,block_self hs _ hx,block_self hs _ hx,block_self hs _ hx,
      block_self hs _ ((P j).grade hx),block_self hs _ ((P i).grade hx),
      block_self hs _ ((P i).lower hx),block_self hs _ ((P j).lower hx)]
    have he := (hc i j hij).mixed hx
    rw [bracket_apply,bracket_apply,sub_add_sub_comm,sub_eq_zero] at he
    exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Action
end
