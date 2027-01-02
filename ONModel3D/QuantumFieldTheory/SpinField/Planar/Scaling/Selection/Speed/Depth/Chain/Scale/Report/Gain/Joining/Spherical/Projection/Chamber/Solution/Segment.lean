module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Path

/-! Both the full pressure trajectory and its initial segment have the
same width at index i. Keep the original depth in that width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Atlas (Cell Resolution)
open Reference.Intermediate (stop)
open scoped Classical

structure Segment (χ : Resolution) (N m : ℕ) (c ρ τ : ℝ) : Prop where
  length : m ≤ N
  close : ∀ i : Fin (m+1), c / χ.width (N-i.val) ≤ ρ
  far : ∀ i : Fin (m+1), τ * (2 / χ.width (N-i.val)) ≤ Real.log 2 * ρ

namespace Segment

variable {χ : Resolution} {N m : ℕ} {c ρ τ : ℝ}

def path (d : Segment χ N m c ρ τ) : Tower.Path χ.b m c ρ τ where
  n i := χ.width (N-i.val)
  positive _ := χ.width_pos _
  next := Tower.Path.consecutive χ d.length
  close := d.close
  far := d.far

theorem full (χ : Resolution) (N : ℕ) (hc : c ≤ 4) : Segment χ N N c 4 0 :=
  ⟨le_rfl,(Tower.Path.full χ N hc).close,(Tower.Path.full χ N hc).far⟩

theorem first (χ : Resolution) (N : ℕ) (hc : c ≤ 4) (ht : τ ≤ Real.log 2) :
    Segment χ N (stop χ.k N) c (χ.radius N) τ :=
  ⟨Nat.sub_le N _,(Tower.Path.first χ N hc ht).close,(Tower.Path.first χ N hc ht).far⟩

end Segment

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
