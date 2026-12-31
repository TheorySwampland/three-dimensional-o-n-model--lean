module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The alarm on the predetermined list is still local. This uses
all enumerated paths, including those that the actual exploration
never takes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Shield.Tree (Balls paths walks forest family roots)
open Sweep (Witness choices)
open scoped Classical

variable {T : Type} {z y : Space} {r R : ℝ} {n m h : ℕ}
    {B : Balls T Space} {L : List Space} {w : Witness T} {i : T}

theorem net_inside (hR : 0 ≤ R) (hr : 0 < r) (hy : y ∈ grid.net z R r) : dist z y ≤ R := by
  change y ∈ net z R r at hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hy
  apply (dist_pi_le_iff hR).mpr
  intro j
  have hu : ((u j).val:ℝ) ≤ 2*R/r :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (u j).isLt)).trans (Nat.floor_le (by positivity))
  rw [Real.dist_eq,abs_le,cell]
  constructor <;> linarith only [(le_div_iff₀ hr).mp hu,mul_nonneg (Nat.cast_nonneg (α := ℝ) (u j).val) hr.le]

local instance : DecidableEq Space := fun _ _ => Classical.propDecidable _

theorem walk_inside (hr : 0 < r) (hl : L ∈ walks grid r h z) (hy : y ∈ L) :
    dist z y ≤ 14*h*r := by
  induction h generalizing z L with
  | zero =>
    rw [walks,mem_singleton] at hl
    simp only [hl,List.mem_singleton] at hy
    simp [hy]
  | succ h ih =>
    rw [walks] at hl
    obtain ⟨x,hx,hm⟩ := mem_biUnion.mp hl
    obtain ⟨l,hL,rfl⟩ := mem_image.mp hm
    rcases List.mem_cons.mp hy with rfl|hy
    · rw [dist_self]
      positivity
    have hd := net_inside (by positivity) hr hx
    rw [Nat.cast_succ]
    linarith only [hd,ih hL hy,dist_triangle z x y]

theorem path_inside (hR : 0 ≤ R) (hr : 0 < r) (hl : L ∈ paths grid z R r h)
    (hy : y ∈ L) : dist z y ≤ R+14*h*r := by
  obtain ⟨x,hx,hl⟩ := mem_biUnion.mp (mem_filter.mp hl).1
  exact (dist_triangle _ x _).trans (add_le_add (net_inside hR hr hx) (walk_inside hr hl hy))

variable [Fintype T]

theorem tree_small (hr : 0 < r) (hw : w ∈ family grid B m n z r) (hi : i ∈ w.high) :
    B.radius i ≤ r/256 := by
  induction n generalizing r z w with
  | zero => simp [family] at hw
  | succ n ih =>
    rcases Tree.mem_family.mp hw with (⟨_,_,rfl⟩|rfl)|⟨_,_,_,u,hu,v,hv,rfl⟩
    · exact (notMem_empty i hi).elim
    · exact (Tree.mem_eligible.mp hi).2.2
    have ht := div_pos hr (by norm_num : (0:ℝ) < 256)
    have hk := (mem_union.mp hi).elim (ih ht hu) (ih ht hv)
    linarith only [hr,hk]

theorem forest_small (hr : 0 < r) (hw : w ∈ forest grid B m n r L) (hi : i ∈ w.high) :
    B.radius i ≤ r/256 := by
  induction L generalizing w with
  | nil =>
    rw [forest,mem_singleton] at hw
    simp [hw] at hi
  | cons y l ih =>
    rw [forest] at hw
    obtain ⟨u,hu,v,hv,rfl⟩ := Tree.mem_join.mp hw
    exact (mem_union.mp hi).elim (tree_small hr hu) (ih hv)

theorem listed {S : Finset T} {ok : Finset T → Prop} (hR : 0 ≤ R) (hr : 0 < r)
    (hs : S ∈ choices (roots grid B m n z R r h) ok) (hi : i ∈ S) :
    dist z (B.center i) ≤ R + (14*h+5)*r ∧ B.radius i ≤ r/256 := by
  obtain ⟨w,hw,⟨he,_⟩,_⟩ := Sweep.mem_choices.mp hs
  obtain ⟨L,hl,hf⟩ := mem_biUnion.mp hw
  obtain ⟨y,hy,hd⟩ := Tree.forest_support hf hr (.inr (he hi))
  exact ⟨by linarith only [path_inside hR hr hl hy,hd,dist_triangle z y (B.center i)],
    forest_small hr hf (he hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
