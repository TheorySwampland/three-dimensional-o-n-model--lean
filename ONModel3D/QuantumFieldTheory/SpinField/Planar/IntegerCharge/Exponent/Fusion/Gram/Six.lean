module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.ScaleSix

/-! Pass both six-spin inequalities to the same separated configuration.
Every two- and four-spin factor uses a subset of its six positions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling Scaling.Collision Filter QFTInfra.Foundation

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    (h : Quad.Data ν S z μ Δ α) {P : Point 2 × Point 2} {s : Point 2}
    {Q : Point 2 × Point 2} {t : Point 2}

include h

theorem rearrange (hi : [P.1,P.2,s,Q.1,Q.2,t].Nodup) :
    Rearrange (physical ν z) P s Q t := by
  have hj := j_limit h hi
  simp at hi
  have hg := g_limit h (x := P.1) (y := Q.1) (by grind)
  have h₁ := f_limit h (P := P) (Q := Q) (by simp; grind)
  have h₂ := f_limit h (P := (P.1,s)) (Q := (Q.1,t)) (by simp; grind)
  have h₃ := f_limit h (P := P) (Q := (Q.1,t)) (by simp; grind)
  have h₄ := f_limit h (P := (P.1,s)) (Q := Q) (by simp; grind)
  exact le_of_tendsto_of_tendsto (hj.mul hg) ((h₁.mul h₂).add (h₃.mul h₄))
    (Eventually.of_forall fun k => read_rearrange h.free z k P s Q t)

theorem remove (hi : [P.1,P.2,s,Q.1,Q.2,t].Nodup) :
    Remove (physical ν z) P s Q t := by
  have hj := j_limit h hi
  simp at hi
  have hg := g_limit h (x := s) (y := t) (by grind)
  have hg₁ := g_limit h (x := s) (y := Q.1) (by grind)
  have hg₂ := g_limit h (x := s) (y := Q.2) (by grind)
  have hf := f_limit h (P := P) (Q := Q) (by simp; grind)
  have hf₁ := f_limit h (P := P) (Q := (t,Q.2)) (by simp; grind)
  have hf₂ := f_limit h (P := P) (Q := (t,Q.1)) (by simp; grind)
  exact le_of_tendsto_of_tendsto hj (((hg.mul hf).add (hg₁.mul hf₁)).add (hg₂.mul hf₂))
    (Eventually.of_forall fun k => read_remove h.free z k P s Q t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
