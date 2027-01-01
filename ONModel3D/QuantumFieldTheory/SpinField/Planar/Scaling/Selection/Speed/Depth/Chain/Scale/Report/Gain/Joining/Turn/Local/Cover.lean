module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Joint
import Mathlib.Tactic.Positivity

/-! The same analytic disk serves every contractive projection of the nonlinear remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Filter Acceleration Acceleration.Scalar
open scoped Topology

variable {E W I B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : I → ℝ → W → E}

theorem projected_cover (cv : Scalar.Cover f) (J : W →L[ℝ] E)
    (P : B → E →L[ℝ] E) (hp : ∀ b, ‖P b‖ ≤ 1) :
    Nonempty (Scalar.Cover (fun (c : I × B) t v => J v + P c.2 (f c.1 t v - J v))) := by
  let A := J.comp (ContinuousLinearMap.snd ℝ ℝ W)
  obtain ⟨u⟩ := Scalar.repeated (fun (_ : ℝ) (v : W) => J v) (A.analyticAt 0) I
  let p (c : I × B) : FormalMultilinearSeries ℝ (ℝ × W) E :=
    fun n => u.terms c.1 n + (P c.2).compContinuousMultilinearMap
      (cv.terms c.1 n - u.terms c.1 n)
  refine ⟨⟨p,max u.scale cv.scale,u.cost + (cv.cost + u.cost),
    lt_of_lt_of_le u.positive (le_max_left ..),
    add_pos u.bound (add_pos cv.bound u.bound),?_,?_⟩⟩
  · intro c n
    have hi := (u.norm c.1 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ u.positive.le (le_max_left u.scale cv.scale) n) u.bound.le)
    have he := (cv.norm c.1 n).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ cv.positive.le (le_max_right u.scale cv.scale) n) cv.bound.le)
    rw [add_mul,add_mul]
    unfold p
    refine (norm_add_le _ _).trans (add_le_add hi ?_)
    exact ((P c.2).norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hp _)).trans
        ((norm_sub_le _ _).trans (add_le_add he hi)))
  filter_upwards [cv.sum,u.sum] with y hy hu c
  exact (hu c.1).add (((hy c.1).sub (hu c.1)).mapL (P c.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
