module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.List
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The chosen mesh places every marked site in the same whole cube. This
estimate covers both the reordered rotated list and the actual rotated tone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Critical Network Filter Finset
open Network.Flow.Mark (Book)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Return.Local
open Magnetic.Word.Geometry (Ready scene)
open Contact (marks)
open Survey (extentBox Index)
open TreeJet.Layout (budget extent_le)
open scoped Classical

variable {κ : Type} {m j : ℕ} {F : Flow.Frame κ} {ε : ℝ}
    {t t' : F.Tone} {v : Contact.Words t} {a : Group3}

theorem radius_mark (hm : F.period = (width m:ℝ)) (b : Book κ) (h : Ready ε t j v)
    (u : Signal.Mark) (hu : u ∈ marks b t j v) : ‖u.1‖ ≤ (extentBox m j:ℝ) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  have hz' := h.safe.allowed _ (Multiset.mem_toList.mp hz)
  rw [Short.mark_eq b.unit _ t z hz']
  have hr := (Signal.place_le t z hz').trans_eq (congrArg ((9:ℝ) * ·) hm)
  have hb := F.period_gt.trans_eq hm
  have he (x : QFTInfra.Foundation.Point 2) :
      Collision.cell (Signal.step F j) x = Smooth.Grid.snap (width m) j x := by
    funext i
    simp only [Smooth.Grid.snap,Collision.cell,Signal.step,hm,div_inv_eq_mul,mul_comm]
  rw [he]
  refine (Survey.snapped (j := j) hb hr).trans ?_
  rw [extentBox,Nat.cast_mul,Nat.cast_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) (width m)]

theorem ordered_radius (hm : F.period = (width m:ℝ)) (b : Book κ) (h : Ready ε t j v)
    (p : Motion a (scene t) (scene t')) (u : Signal.Mark) (hu : u ∈ p.ordered b j v) :
    ‖u.1‖ ≤ (extentBox m j:ℝ) := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ((p.perm b j v).mem_iff.mpr hu)
  simpa only [turnMark,site_norm] using radius_mark hm b h z hz

theorem extent_coordinate (m j : ℕ) :
    (extentBox m j:ℝ) ≤ 12 * (width m:ℝ)^(j+1) := by
  rw [extentBox,Nat.cast_mul,Nat.cast_pow,pow_succ',← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  linarith only [show (1:ℝ) ≤ width m from Nat.one_le_cast.mpr (width_pos m)]

theorem included {w : List Signal.Mark} (hj : 1 ≤ j)
    (h : ∀ u ∈ w, ‖u.1‖ ≤ (extentBox m j:ℝ)) :
    ∀ i : Index w, (w.get i).1 ∈ box (Probe.size (budget m 1) j) :=
  fun i => mem_box_norm.mpr (((h _ (List.get_mem w i)).trans (extent_le m 1 hj)).trans
    (Nat.le_ceil _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
