module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabPin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann
import Mathlib.MeasureTheory.Integral.Prod

/-! Before any limit we can keep the same magnetic test and read every
spin on its projection onto the time-zero lattice plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Margin (pinPoint pinPoint_apply)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {a : Spacing}

def pin (b : Bool) (u : Site) : Site := fun i => if b && i == 0 then 0 else u i

def freeze (b : Bool) (σ : SpinConfiguration 2) : SpinConfiguration 2 := σ ∘ pin b

theorem pin_cell (b : Bool) (a : Spacing) (x : Point 2) :
    pin b (cell a x) = cell a (pinPoint b x) := by
  funext i
  rw [pin,Collision.cell,Collision.cell,pinPoint_apply]
  split <;> simp

theorem continuous_freeze (b : Bool) : Continuous (freeze b) :=
  continuous_pi fun u => continuous_apply (pin b u)

def sample (S : LatticeFamily) (z : UnitFn) (a : Spacing) (f : RealTest)
    (b : Bool) (σ : SpinConfiguration 2) : ℝ :=
  field S z a (freeze b σ) (componentTest 0 f)

theorem measurable_sample (hS : IsRawField S) (z : UnitFn) (a : Spacing)
    (f : RealTest) (b : Bool) : Measurable (sample S z a f b) :=
  (continuous_eval_const (componentTest 0 f)).measurable.comp
    (((lattice_scaled hS z a).1).comp (continuous_freeze b).measurable)

theorem sample_false (S : LatticeFamily) (z : UnitFn) (a : Spacing)
    (f : RealTest) (σ : SpinConfiguration 2) :
    sample S z a f false σ = field S z a σ (componentTest 0 f) := rfl

private theorem sample_integral (hS : IsRawField S) (ha : a.val ≤ 1) (z : UnitFn)
    (f : RealTest) (b : Bool) (σ : SpinConfiguration 2) :
    sample S z a f b σ = (z a).val * ∫ x, reading a f (freeze b σ) x := by
  rw [sample,field,smul_apply,smul_eq_mul,integral_reading hS ha]

theorem sample_memLp (ν : State) (hS : IsRawField S) (ha : a.val ≤ 1) (z : UnitFn)
    (f : RealTest) (b : Bool) : MemLp (sample S z a f b) 2 ν.toMeasure := by
  refine (memLp_const ((z a).val * ∫ x, |f (rounded a x)|)).mono'
    (measurable_sample hS z a f b).aestronglyMeasurable ?_
  filter_upwards with σ
  rw [sample_integral hS ha, norm_mul,Real.norm_eq_abs,abs_of_pos (z a).property]
  refine mul_le_mul_of_nonneg_left (le_trans (norm_integral_le_integral_norm _) ?_) (z a).property.le
  apply integral_mono_of_nonneg (by filter_upwards with x; exact norm_nonneg _)
    (integrable_rounded f ha).abs
  exact Eventually.of_forall (reading_le a f (freeze b σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
end
