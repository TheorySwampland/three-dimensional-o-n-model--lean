module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Adjacent.Evaluation.Extract

/-! Read constants and finite sums, then specialize to the untransformed first observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation

open Finset PowerSeries WordJet
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor.Marginal.Grade (linked agrees basis mono span)
open Actual.Overlap.Interpolation (whole)
open Actual.Update.Power (extract weight_power)
open scoped Classical

variable {N m n d k h : ℕ} {F G : Direction} {f g : ℝ → ℝ}

open Actual.Ancestor
open Selection.Path (origin)
open Selection.Path.Series (origin_comp)
open Lag (replace)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : FormalMultilinearSeries ℝ E E} {x : E} {u v : E → Direction}

theorem Models.constant (k : ℕ) (x : E) (hT : T 0 = 0) (c : ℝ) :
    Models k 0 T x (fun _ => C c) (fun _ => c) :=
  ⟨Arm.Graded.constant c,by rw [Lag.replace_constant hT]; exact Fits.constant ..⟩

theorem Models.sum {I : Type} {U : I → E → Direction} {a : I → ℝ → ℝ} {S : Finset I}
    (hT : T 0 = 0) (h : ∀ i ∈ S, Models k m T x (U i) (a i)) :
    Models k m T x (fun z => ∑ i ∈ S, U i z) (fun t => ∑ i ∈ S, a i t) := by
  have hu : ∀ i ∈ S, Arm.Graded (U i) := fun i hi => (h i hi).1
  refine ⟨Arm.Graded.sum hu,?_⟩
  rw [Lag.replace_sum hT hu]
  exact Fits.sum fun i hi => (h i hi).2

theorem Models.identity (h : Models k m (FormalMultilinearSeries.id ℝ E 0) x u f) :
    Fits k m (u x) f := by
  refine h.2.congr (fun i _ => ?_) (fun _ => rfl)
  rw [replace,FormalMultilinearSeries.comp_id,Word.Profile.ray,coeff_mk,h.1.diagonal]

theorem Models.add (h : Models k m T x u f) (h' : Models k m T x v g) (hT : T 0 = 0) :
    Models k m T x (fun z => u z+v z) (fun t => f t+g t) := by
  refine ⟨h.1.add h'.1,?_⟩
  rw [Lag.replace_add hT h.1 h'.1]
  exact h.2.add h'.2

theorem Models.mono (h : Models k m T x u f) (hk : d ≤ k) (hm : m ≤ n) :
    Models d n T x u f :=
  ⟨h.1,h.2.mono hk hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Adjacent.Evaluation
end
