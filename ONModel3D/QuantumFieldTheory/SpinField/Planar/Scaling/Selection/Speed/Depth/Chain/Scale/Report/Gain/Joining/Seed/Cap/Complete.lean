module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Adjoint
import Mathlib.Tactic.Linarith
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale

/-! The fixed cube contains every inner tile. Deleting the stated
coarse box leaves a uniform physical gap to every remaining spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos region region_box)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Block (inflate)
variable {d L m r : ℕ} {x y : Site}

namespace Square

theorem cover (d L : ℕ) : region 0 L (box d) ⊆ rect (corners d L) := by
  rw [region_box,rectangle]
  intro x hx
  rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box] at hx ⊢
  refine hx.trans (Nat.cast_le.mpr ?_)
  rw [radius,show width d = 2*d+1 by rfl,add_mul,mul_assoc,one_mul]
  have hh : L ≤ width L := by unfold width; omega
  omega

theorem separation (hr : 2*width d ≤ r)
    (hx : x ∈ rect (corners d L)) (hy : y ∉ region 0 L (box (combine r m))) :
    1/10 ≤ (unit d L).val * ‖x-y‖ := by
  rw [rectangle,Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,sub_zero] at hx
  rw [region_box,Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,sub_zero] at hy
  have hb : 2*radius d L ≤ combine r m * width L + L := by
    rw [radius,← mul_assoc]
    exact le_trans (Nat.mul_le_mul_right _ (hr.trans (Recovery.Layer.Band.Tree.le_combine r m)))
      (Nat.le_add_right ..)
  have he := Nat.cast_le (α := ℝ) |>.mpr hb
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  have hd : (radius d L:ℝ) ≤ ‖x-y‖ := by
    have ht := norm_le_norm_sub_add y x
    rw [norm_sub_rev] at ht
    linarith only [he,hx,not_le.mp hy,ht]
  exact le_trans (by rw [scale]; norm_num : 1/10 ≤ (unit d L).val * radius d L)
    (mul_le_mul_of_nonneg_left hd (unit d L).property.le)

end Square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! Apply the physical one-sided prediction theorem on the same
sequence of caps. No exterior field is included in the observations. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos region)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Block (inflate)
variable {d L m r : ℕ} {x y : Site}

namespace Square

open NonGaussian
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {u : ℕ → Cut} {a : ℕ → ℕ} {μ : FieldLaw 2}

theorem vanishing (ha : Tendsto a atTop atTop) (d : ℕ) :
    Vanishing (unit d ∘ a) := by
  have ht : Tendsto (fun i => combine (size d) (a i)) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left _ _) ha
  exact Meet.Restart.mesh_limit.comp ht

theorem complete (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Tendsto a atTop atTop)
    (h : Tendsto (fun i => law ν S z (unit d (a i))) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : Recovery.Block.Generates shell μ u) (hr : 2*width d ≤ r) :
    Recovery.Block.Distance.One
      (fun i => (rect (corners d (a i)) : Set Site))
      (fun i => (region 0 (a i) (box (combine r m)) : Set Site)ᶜ)
      ν S z (unit d ∘ a) u := by
  refine Recovery.Block.Distance.inner (e := fun i => corners d (a i)) hν hS
    (vanishing ha d) h hμ opened hu ordered ?_ ?_ (by norm_num : (0:ℝ) < 1/10) strip Set.sdiff_subset ?_
  · simp only [Function.comp_apply,left]
    exact tendsto_const_nhds
  · simp only [Function.comp_apply,right]
    exact tendsto_const_nhds
  exact .of_forall fun _ _ hx _ hy => separation hr hx hy

end Square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
