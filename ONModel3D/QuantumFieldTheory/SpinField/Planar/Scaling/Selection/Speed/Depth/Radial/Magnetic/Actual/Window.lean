module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift
import Mathlib.Tactic.Choose

/-! Recenter the measured series throughout one common depth.
Outside that depth the center itself supplies the unused rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row

open Filter Asymptotics Reference Meet Meet.Posterior Meet.Trajectory Meet.Resolvent
open Meet.Weight (actual)
open scoped Topology

def index (w J : ℕ → ℝ) (s : ℕ) (i : ℤ) :=
  if i.natAbs ≤ actual w J s then move i s else s

theorem index_dist (w J : ℕ → ℝ) (s : ℕ) (i : ℤ) :
    Nat.dist s (index w J s i) ≤ actual w J s := by
  unfold index
  split
  · unfold move Nat.dist
    omega
  simp

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l f : Filter ℕ} {w J : ℕ → ℝ}
    {F : ℕ → Row (Test.tests A) X} {r : Row (Test.tests A) X}

def rows (w J : ℕ → ℝ) (F : ℕ → Row (Test.tests A) X) (s : ℕ) (i : ℤ) :=
  F (index w J s i)

theorem index_limit (hw : PositiveScale f w) (hJ : Depth.Common f w J)
    (hl : l ≤ f) (i : ℕ → ℤ) : Tendsto (fun s => index w J s (i s)) l f := by
  refine (hJ.moves hw (L := 1) ?_).mono_left hl
  filter_upwards with s
  rw [one_mul]
  exact Nat.cast_le.mpr (index_dist _ _ _ _)

theorem Returns.growth (h : Returns f F r) (hw : PositiveScale f w)
    (hJ : Depth.Common f w J) (hl : l ≤ f) :
    Growth l (fun s i => (rows w J F s i).terms) := by
  intro k
  obtain ⟨C,hC⟩ := (h.bounded k).bound
  have hb : ∀ᶠ t in f, ‖(F t).terms k‖ ≤ C := by simpa only [norm_one,mul_one] using hC
  refine (Mild.const l C).mono ?_
  filter_upwards [(hJ.contains hw hb 1).filter_mono hl] with s hs i
  rw [one_mul] at hs
  exact inside ((index_dist w J s i).trans_lt (Nat.cast_lt.mp hs))

theorem Returns.follows [FiniteDimensional ℝ X] (h : Returns f F r)
    (hw : PositiveScale f w) (hJ : Depth.Common f w J) (hl : l ≤ f) :
    Follows l (actual w J) (rows w J F) r := by
  refine ⟨h.growth hw hJ hl,?_,?_⟩
  · intro i k v
    exact (h.limit k v).comp (index_limit hw hJ hl (fun _ => i))
  let err (s : ℕ) (i : ℤ) := ‖first r.terms - first (rows w J F s i).terms‖
  choose i _ hi using fun s => Finset.exists_max_image (interval (actual w J s)) (err s)
    ⟨0,member.mpr (by simp)⟩
  refine ⟨fun s => err s (i s),?_,.of_forall fun s => ⟨norm_nonneg _,hi s⟩⟩
  have ht := (tendsto_const_nhds (x := first r.terms)).sub (h.linear.comp (index_limit hw hJ hl i))
  rw [sub_self] at ht
  simpa only [norm_zero,Function.comp_apply,err,rows] using ht.norm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row
end
