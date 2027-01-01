module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Multilinear
public import Mathlib.Analysis.Analytic.Basic

/-! A pointwise operation on bounded arrays. It is enough
to construct a bounded output near zero. Away from that
region the fallback belongs to every additive symmetry sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology


variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}


def focus (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ι) :
    ℝ × Sheet ι E →L[ℝ] ℝ × E :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (get (fun _ => E) i)

theorem focus_apply (x : ℝ × Sheet ι E) : focus E i x = (x.1,x.2 i) := rfl

theorem focus_le (x : ℝ × Sheet ι E) : ‖focus E i x‖ ≤ ‖x‖ := by
  rw [focus_apply,Prod.norm_def,Prod.norm_def]
  exact max_le_max le_rfl (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _)

theorem focus_norm (i : ι) : ‖focus E i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact focus_le x

variable (f : ι → ℝ → E → F)

def parallel (t : ℝ) (x : Sheet ι E) : Sheet ι F := by
  classical
  exact if h : ∃ y : Sheet ι F, ∀ i, y i = f i t (x i) then h.choose else 0

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem parallel_eq {t : ℝ} {x : Sheet ι E} {y : Sheet ι F}
    (h : ∀ i, y i = f i t (x i)) : parallel f t x = y := by
  have he : ∃ y : Sheet ι F, ∀ i, y i = f i t (x i) := ⟨y,h⟩
  rw [parallel,dite_eq_left he]
  exact lp.ext (funext fun i => (he.choose_spec i).trans (h i).symm)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem parallel_zero {t : ℝ} (h : ∀ i, f i t 0 = 0) : parallel f t 0 = 0 := by
  exact parallel_eq f (fun i => (h i).symm)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem parallel_mem (P : AddSubgroup F) (t : ℝ) (x : Sheet ι E)
    (h : ∀ i, f i t (x i) ∈ P) (i : ι) : parallel f t x i ∈ P := by
  unfold parallel
  split
  · rename_i he
    rw [he.choose_spec i]
    exact h i
  exact P.zero_mem


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
