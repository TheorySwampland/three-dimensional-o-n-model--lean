module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Limit.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Table
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Lattice

/-! Half-plane stability for the full-mesh magnetic field by sampling
each compact window in the prescribed unit, then passing every fixed
charged moment to the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical NonGaussian Filter

variable {I : Type} {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem law_halfPlane (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : UnitFn) (a : Spacing) : Stable.HalfPlane Window (moment (law ν S z a)) := by
  refine ((Stable.window hν).pull (V := Window) (Split.weight z a)
    (fun _ hu => Split.weight_nonneg z a hu)).congr ?_
  intro p n hp hn
  have he := Split.table ν hS z a (p := p) (n := n)
    (fun f hf => (hp f hf).1) (fun f hf => (hn f hf).1)
  rw [← he]
  exact (law_moment_real hν hS z a hp hn).symm

/-- The insertion inequalities apply to arbitrary fixed and optional
labels. No nonvanishing hypothesis on the remaining word is needed. -/
theorem Input.halfPlane (h : Input ν S z μ Δ) : Stable.HalfPlane Window (moment μ) :=
  Stable.HalfPlane.of_tendsto (L := atBot) (F := fun a => moment (law ν S z a))
    (Eventually.of_forall fun a => law_halfPlane h.free h.raw z a)
    fun p n _ _ => tendsto_moment h.limit p n

theorem Input.halfPlane_labels (h : Input ν S z μ Δ) (f : I → RealTest)
    (hf : ∀ i, Window (f i)) (r s : I → ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Stable.HalfPlane (fun _ => True)
      (Stable.scaled (fun p n => moment μ (p.map f) (n.map f)) r s) :=
  (h.halfPlane.pull f (fun i _ => hf i)).scale r s (fun i _ => hr i) (fun i _ => hs i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
