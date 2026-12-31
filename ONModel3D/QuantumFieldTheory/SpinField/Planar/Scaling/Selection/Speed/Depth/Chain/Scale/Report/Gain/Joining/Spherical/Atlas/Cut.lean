module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The same localizing operators act on the two spin components
and intertwine the physical reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

open Letter.Packet.Field.Plane (above mirrorTest mirror_test_apply)
open Function (HasTemperateGrowth)
open Metric Set

namespace Resolution

variable (s : Resolution) (m : ℕ)


def cut (i : Fin (s.count m)) : SpinTest 2 →L[ℝ] SpinTest 2 :=
  SchwartzMap.smulLeftCLM _ ((s.window m).χ i)

theorem cut_apply (i : Fin (s.count m)) (f : SpinTest 2) (x : Point 2) :
    s.cut m i f x = (s.window m).χ i x • f x :=
  SchwartzMap.smulLeftCLM_apply_apply ((s.window m).growth i) f x

theorem cut_total (f : SpinTest 2) : ∑ i, s.cut m i f = f := by
  apply SchwartzMap.ext
  intro x
  rw [_root_.sum_apply]
  simp_rw [cut_apply]
  rw [← Finset.sum_smul,(s.window m).total,one_smul]

theorem cut_mirror (i : Fin (s.count m)) (f : SpinTest 2) :
    s.cut m (s.pair m i) (mirrorTest f) = mirrorTest (s.cut m i f) := by
  apply SchwartzMap.ext
  intro x
  have h := (s.window m).reflects i (Collision.Mirror.point (1/2) x)
  rw [Collision.Mirror.point_involutive (1/2)] at h
  rw [mirror_test_apply,cut_apply,cut_apply,mirror_test_apply,h]

theorem cut_bound (i : Fin (s.count m)) (f : SpinTest 2) (x : Point 2) :
    ‖s.cut m i f x‖ ≤ ‖f x‖ := by
  rw [cut_apply,norm_smul,Real.norm_of_nonneg ((s.window m).nonneg _ _)]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [← (s.window m).total x]
  exact Finset.single_le_sum (f := fun j => (s.window m).χ j x)
    (fun _ _ => (s.window m).nonneg _ _) (Finset.mem_univ i)

theorem cut_local {f : SpinTest 2} {i : Fin (s.count m)} (h : s.cut m i f ≠ 0) :
    ∃ x ∈ tsupport ⇑f, dist (s.center m i) (embed x) ≤ s.radius m := by
  obtain ⟨x,hx⟩ : ∃ x, s.cut m i f x ≠ 0 := by
    by_contra! he
    exact h (SchwartzMap.ext he)
  rw [cut_apply] at hx
  have hw : (s.window m).χ i x ≠ 0 := fun he => hx (by rw [he,zero_smul])
  have hf : f x ≠ 0 := fun he => hx (by rw [he,smul_zero])
  exact ⟨x,subset_tsupport _ hf,(dist_comm _ _).trans_le
    (((s.window m).near i x hw).le.trans (s.fine_le m))⟩

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
