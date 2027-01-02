module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Cube
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Fit the central observation window inside the actual descendant boxes and retain the unit cube at the top. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct

open Filter Finset Reference
open Acceleration.Register (Geometry)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos index)
open Precision.Circuit (boxes boxes_top boxes_inside child_mem_iff)
open scoped Classical

variable {m N n i : ℕ} {H r u δ : ℝ}

def domain (m N j : ℕ) := boxes m N 1 (j-1)

theorem domain_zero (m N : ℕ) : domain m N 1 = box (Joining.Experiment.reach m N 1) := by
  rw [domain,boxes,Nat.sub_self,Nat.sub_zero]

theorem domain_last (m N : ℕ) : domain m N (N+1) = box 1 := by
  rw [domain,Nat.add_sub_cancel,boxes_top]

theorem domain_child (hi : i < N) (x : Site) :
    x ∈ domain m N (i+1) ↔ index 0 m x ∈ domain m N (i+2) := by
  rw [domain,domain,Nat.add_sub_cancel,show i+2-1=i+1 by omega]
  exact child_mem_iff hi x

theorem plain {A : Type} [MeasurableSpace A] {Z : Tilt A}
    (hz : Z.zone = box (Joining.Experiment.reach m N 1)) :
    Packet.Plain m H (domain m N) N Z := by
  refine ⟨(domain_zero m N).trans hz.symm,?_⟩
  rintro (_|i) hi hj
  · omega
  simp only [domain,Nat.add_sub_cancel]
  exact boxes_inside (by omega)

theorem extent_le (m N : ℕ) : width m ^ N ≤ Joining.Experiment.reach m N 1 := by
  have h := Acceleration.Order.width_reach m N 1
  have h₁ : 1 ≤ width m ^ N := one_le_pow₀ (width_pos m)
  rw [show width 1 = 3 from rfl,show width (Joining.Experiment.reach m N 1) = 2*Joining.Experiment.reach m N 1+1 from rfl] at h
  omega

theorem interior (geo : Geometry m H r u δ) (hn : n ≤ N) :
    Packet.Interior m n (domain m N) := by
  intro j hj _ x hx
  have hw : 1 ≤ (width m:ℝ) := one_le_two.trans (by linarith only [geo.broad])
  refine Critical.mem_box_norm.mpr (hx.trans ?_)
  have he : n-j ≤ N-(j-1) := by omega
  refine (div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans
    ((pow_le_pow_right₀ hw he).trans ?_)
  exact_mod_cast extent_le m (N-(j-1))

theorem measured_subset (geo : Geometry m H r u δ) (hn : n ≤ N) :
    Translation.window n ⊆ box (Joining.Experiment.reach m N 1) := by
  have he : 2 ≤ width m := by exact_mod_cast (by linarith only [geo.broad] : 2 ≤ (width m:ℝ))
  have hh := (Nat.pow_le_pow_left he n).trans (Nat.pow_le_pow_right (width_pos m) hn)
  intro x hx
  exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp hx).trans
    (Nat.cast_le.mpr (hh.trans (extent_le m N))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct
end
