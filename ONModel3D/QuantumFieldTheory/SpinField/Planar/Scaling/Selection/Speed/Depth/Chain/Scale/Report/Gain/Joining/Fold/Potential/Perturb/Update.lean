module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Layers
import Mathlib.Tactic.Abel

/-! Separate the translation defect of the potential from the honest directional derivative of the signed row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb

open Finset Reference
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update.Power (Pair Form extract extract_sum recover update update_form)
open Actual.Jet (curve)
open scoped Classical

open Actual.Update (Layers vary)
open Actual.Update.Power (centralMap center)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s d n N k M : ℕ} {K : Channel (width m) A} {q z : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

open Actual.Polynomial (nonlinear pieces)

def drift (D : ℕ) (H V : Layers A) : Layers A :=
  ∑ d ∈ range D, Variation.gap hc hq z d H V

def square (s D : ℕ) (u v : Pair A s) (a : ℝ) :=
  ∑ d ∈ range D, remainder (d+2) (nonlinear hc hq hz s d) u v a

theorem slope_eq (d : ℕ) (u v : Pair A s) :
    slope (d+2) (nonlinear hc hq hz s d) u v =
    marked hc hq hz s d (u,v) + (Variation.gap hc hq z d u.1 v.1,0) := by
  apply Prod.ext
  · simp only [slope,nonlinear,marked,direction,Variation.gap,extract,Prod.fst_sum,
      Prod.smul_fst,Prod.fst_add,update,add_sub_cancel]
  simp only [slope,nonlinear,marked,direction,extract,Prod.snd_sum,Prod.smul_snd,
    Prod.snd_add,add_zero]

theorem full (u v : Pair A s) (a : ℝ) (D : ℕ) :
    pieces (nonlinear hc hq hz s) D (u+a • v) =
      pieces (nonlinear hc hq hz s) D u +
        a • ((∑ d ∈ range D, marked hc hq hz s d (u,v)) + (drift hc hq (z := z) D u.1 v.1,0)) +
        a^2 • square hc hq hz s D u v a := by
  have he (d : ℕ) := second (by omega : 1 ≤ d+2)
    (update_form hc hq hz s (d+1)) u v a
  have hf (d : ℕ) : nonlinear hc hq hz s d (u+a • v) =
      nonlinear hc hq hz s d u +
        a • (marked hc hq hz s d (u,v) + (Variation.gap hc hq z d u.1 v.1,0)) +
        a^2 • remainder (d+2) (nonlinear hc hq hz s d) u v a := by
    rw [← slope_eq]
    exact he d
  have hm : (drift hc hq (z := z) D u.1 v.1, (0 : Reverse.Row A s)) =
      ∑ d ∈ range D, (Variation.gap hc hq z d u.1 v.1, (0 : Reverse.Row A s)) := by
    apply Prod.ext <;> simp [drift,Prod.fst_sum,Prod.snd_sum]
  simp only [pieces,hf,sum_add_distrib,← smul_sum,square,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb
end
