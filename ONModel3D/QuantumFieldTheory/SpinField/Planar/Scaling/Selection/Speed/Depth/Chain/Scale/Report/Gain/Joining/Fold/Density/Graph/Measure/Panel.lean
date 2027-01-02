module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Unit

/-! Transport the full conditioned word through a chart before changing the signs of the time offset. Every marginal, marked test and reference pair is read in the same panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Reference WordJet PowerSeries Finset
open Lag (replace replace_path replace_constant replace_mul line_zero)
open Arm (Graded)
open Profile (unitSeries unit_graded unit_zero path_mul path_inv path_root)
open scoped Classical

variable {A X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {R : FormalMultilinearSeries ℝ X X} {f : X → Direction}
    {U V : ℤ → Expansion ℕ A X} {s j k s' j' : ℕ} {P : Profile.Panel A}
    {g : P.Test → X → Direction}

theorem base (R : FormalMultilinearSeries ℝ X X) (hf : Graded f) :
    Profile.base (replace R f) = Profile.base f := by
  rw [Profile.base,replace_path,Profile.path_mass hf]
  rfl

theorem density (hR : R 0 = 0) (hf : Graded f) (x : X) :
    replace R (unitSeries f) x = unitSeries (replace R f) x := by
  unfold unitSeries
  rw [base R hf]
  by_cases h : Profile.base f = 0
  · simp only [ite_eq_left h,replace_path,Profile.path_one (line_zero hR x)]
  simp only [ite_eq_right h]
  rw [replace_mul hR (Graded.constant _) hf,replace_constant hR]

theorem leg (hR : R 0 = 0) (hg : ∀ a, Graded (g a)) (o : P.Ω) (i : P.I) (x : X) :
    replace R (P.leg g o i) x = P.leg (fun a => replace R (g a)) o i x := by
  have hm := unit_graded (hg (P.marginal o i))
  have hp := unit_graded (hg (P.pair i))
  have hz := unit_zero (hg (P.pair i))
  have hd := hm.mul (hp.root hz)
  have ht := (Graded.constant (P.scale g o i)).mul (hg (P.marked o i))
  unfold Profile.Panel.leg
  rw [replace_mul hR hd.inv ht,replace_mul hR (Graded.constant _) (hg _),
    replace_constant hR,replace_path,path_inv (line_zero hR x) hd,path_mul (line_zero hR x) hm
      (hp.root hz),path_root (line_zero hR x) hp hz,← replace_path,← replace_path,
    density hR (hg _),density hR (hg _)]
  simp only [Profile.Panel.scale,base R (hg _)]

theorem panel (hR : R 0 = 0) (hg : ∀ a, Graded (g a)) (x : X) :
    replace R (P.series g) x = P.series (fun a => replace R (g a)) x := by
  have hl (o : P.Ω) (i : P.I) := P.graded_leg g hg o i
  have h (o : P.Ω) := Graded.prod (s := P.legs) (fun i _ => hl o i)
  unfold Profile.Panel.series
  rw [Lag.replace_sum hR (fun o _ => (hg (P.joint o)).mul (h o))]
  refine sum_congr rfl fun o _ => ?_
  rw [replace_mul hR (hg _) (h o)]
  refine congrArg (replace R (g (P.joint o)) x * ·) ?_
  rw [replace_path,Profile.path_prod (line_zero hR x)
    (u := P.leg g o) (fun i _ => hl o i)]
  refine prod_congr rfl fun i _ => ?_
  rw [← replace_path,leg hR hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
