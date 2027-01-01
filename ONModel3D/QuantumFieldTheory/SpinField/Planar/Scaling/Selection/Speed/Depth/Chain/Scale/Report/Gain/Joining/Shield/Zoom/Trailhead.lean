module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Trail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical grid realizes every permitted root list along one
short path, including the pools on the high side of its forest. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open Shield.Lattice (Mesh Space)
open Frontier (Layout Batch Children)
open scoped Classical

variable {T : Type} {R v r : ℝ} {k b : ℕ}
    {M : Mesh T R k} {D : Layout T}
    {I S : Finset T} {e : T}

open Shield.Lattice (net grid cell)
open Shield.Tree (walks paths roots forest_support)

theorem net_step {x y : Space} (hr : 0 < r) (hy : y ∈ net x (14*r) r) :
    dist x y ≤ 14*r := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
  have hu : ((i j).val:ℝ)*r ≤ 2*(14*r) := by
    apply (le_div_iff₀ hr).mp
    exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (i j).isLt)).trans
      (Nat.floor_le (by positivity))
  rw [Real.dist_eq,abs_le,cell]
  constructor <;> linarith only [hu, show 0 ≤ ((i j).val:ℝ)*r by positivity]

local instance (priority := 2000) : DecidableEq Space := fun _ _ => Classical.propDecidable _


theorem realize {n : ℕ} {x : Space} {L : List Space} (hr : 0 < r)
    (hw : L ∈ walks grid r n x) :
    ∃ f : ℕ → Space, f 0 = x ∧ (∀ j < n, dist (f j) (f (j+1)) ≤ 14*r) ∧
      ∀ y ∈ L, ∃ j ≤ n, f j = y := by
  induction n generalizing x L with
  | zero =>
    rw [walks,mem_singleton] at hw
    refine ⟨fun _ => x,rfl,fun _ h => (Nat.not_lt_zero _ h).elim,?_⟩
    intro y hy
    exact ⟨0,le_rfl,(List.mem_singleton.mp (hw ▸ hy : y ∈ [x])).symm⟩
  | succ n ih =>
    rw [walks] at hw
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp hw
    obtain ⟨l,hl,rfl⟩ := mem_image.mp h
    obtain ⟨f,he,hd,hf⟩ := ih hl
    refine ⟨fun j => Nat.casesOn j x f,rfl,?_,?_⟩
    · rintro (_|j) hj
      · change dist x (f 0) ≤ 14*r
        rw [he]
        exact net_step hr hz
      exact hd j (Nat.lt_of_succ_lt_succ hj)
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨0,Nat.zero_le _,rfl⟩
    obtain ⟨j,hj,he⟩ := hf y hy
    exact ⟨j+1,Nat.succ_le_succ hj,he⟩

theorem trailhead [Fintype T] {m n h : ℕ} {x : Space} {w : Sweep.Witness T}
    (hr : 0 < r) (hm : ∀ i, M.width i ≤ r)
    (hw : w ∈ roots grid M.balls m n x v r h)
    (hc : h+1 ≤ I.card) (hi : I ⊆ w.high) : Trail M r I := by
  obtain ⟨l,hl,hw⟩ := mem_biUnion.mp hw
  obtain ⟨z,_,hz⟩ := mem_biUnion.mp (mem_filter.mp hl).1
  obtain ⟨f,_,hd,hf⟩ := realize hr hz
  refine ⟨h,hc,f,hd,?_⟩
  intro i he
  obtain ⟨y,hy,hd⟩ := forest_support hw hr (.inr (hi he))
  obtain ⟨j,hj,rfl⟩ := hf y hy
  change dist (f j) (M.center i) ≤ 5*r at hd
  exact ⟨j,hj,by linarith only [hd,hm i]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
