module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Control

/-! Use the same node for the weight, its projected inverse and the test through centering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open Marginal
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {k : ℕ}
    {f W : Ω → Direction} {F V : ℝ → Ω → Direction}

theorem total (h : ∀ y, Grade.linked k (f y,fun t => F t y)) :
    Grade.linked k (∑ y, f y,fun t => ∑ y, F t y) := by
  have ht := Grade.linked.sum (s := univ)
    (f := fun y => (f y,fun t => F t y)) (fun y _ => h y)
  rw [show (∑ y, f y,fun t => ∑ y, F t y) = ∑ y, (f y,fun t => F t y) by
    apply Prod.ext
    · simp only [Prod.fst_sum]
    funext t
    simp only [Prod.snd_sum,Finset.sum_apply]]
  exact ht

theorem scale {g : Direction} {G : ℝ → Direction} (c : ℝ) (h : Grade.linked k (g,G)) :
    Grade.linked k (C c*g,fun t => C c*G t) := by
  simpa only [← smul_eq_C_mul] using! h.smul c

theorem projected (p : Law Ω) (b : Ω → I) (x : Ω)
    (h : ∀ y, Grade.linked k (f y,fun t => F t y)) :
    Grade.linked k (project univ p.mass b f x,fun t => project univ p.mass b (F t) x) := by
  simp only [project_eq]
  exact total (F := fun t y => C (kernel univ p.mass b x y)*F t y)
    (fun y => scale _ (h y))

theorem residual (p : Law Ω) (b : Ω → I) (x : Ω)
    (h : ∀ y, Grade.linked k (f y,fun t => F t y))
    (hW : ∀ y, Grade.linked k (W y,fun t => V t y))
    (hw : ∀ y, constantCoeff (W y) = 1)
    (hv : ∀ t y, constantCoeff (V t y) = 1) :
    Grade.linked k (centeredTest p b W f x,fun t => centeredTest p b (V t) (F t) x) := by
  have hu := inverse (projected p b x hW) (project_one p.positive hw b x)
    (fun t => project_one p.positive (hv t) b x)
  have hg := projected p b x (f := fun y => W y * f y)
    (F := fun t y => V t y * F t y) (fun y => (hW y).mul (h y))
  exact (h x).sub (hg.mul hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
