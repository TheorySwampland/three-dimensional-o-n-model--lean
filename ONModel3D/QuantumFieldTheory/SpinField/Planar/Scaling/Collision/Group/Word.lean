module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Positive

/-! Two neutral words may be kept intact in the continuum comparison.
The second word is reversed in the error of the lower bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Filter Critical NonGaussian
open Removal (sample sample_all sample_value)
open Group.Word

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
  {p n a b : List RealTest}

theorem law_group (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (d : Spacing) (hp : Windows p) (hn : Windows n)
    (ha : Windows a) (hb : Windows b) (he : a.length = b.length) :
    Bound (moment (law ν S z d)) p n a b := by
  have h := Group.Word.positive hν (sample_all hS z d hp) (sample_all hS z d hn)
    (sample_all hS z d ha) (sample_all hS z d hb) (by simpa only [List.length_map] using he)
  have hf := Bound.pull (sample hS z d) h
  simpa only [sample_value] using hf

theorem Input.group (h : Input ν S z μ Δ)
    (hp : Windows p) (hn : Windows n) (ha : Windows a) (hb : Windows b)
    (he : a.length = b.length) : Bound (moment μ) p n a b :=
  Bound.of_tendsto (L := atBot) (A := fun d => moment (law ν S z d))
    (Eventually.of_forall fun d => law_group h.free h.raw z d hp hn ha hb he)
    (fun p n => tendsto_moment h.limit p n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
