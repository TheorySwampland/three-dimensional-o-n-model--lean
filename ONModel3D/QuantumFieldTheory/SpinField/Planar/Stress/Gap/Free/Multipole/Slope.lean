module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Comparison
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Shell
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.Ring

/-!
# An interior derivative estimate by plane comparison

On a half ball a harmonic difference is majorized by the same quadratic
barrier used for the punctured Liouville theorem. Dividing by the
height and sending it to zero bounds the normal derivative.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole

open MeasureTheory Metric
open StatisticalMechanics.PhaseDiagram.Decay
open OrderedPhase.Newton (laplacian slope continuous_laplacian compact_laplacian)

variable {f : Space → ℝ} {R r s : ℝ} {x y : Space}
variable {i : Fin 3} {M : ℝ}

theorem axis_deriv (hf : Differentiable ℝ f) (x : Space) (i : Fin 3) (r : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • basis i))
      (OrderedPhase.Newton.slope f i (x + r • basis i)) r := by
  have he : HasDerivAt (fun t : ℝ => x + t • basis i) (basis i) r := by
    simpa using! ((hasDerivAt_id' r).smul_const (basis i)).const_add x
  exact (hf _).hasFDerivAt.comp_hasDerivAt r he

theorem trace_laplacian (hf : ContDiff ℝ 2 f) (x : Space) :
    TraceAt f x (laplacian f x) := by
  refine ⟨fun i => slope (slope f i) i x,fun i => ?_,rfl⟩
  refine ⟨fun t => slope f i (x + t • basis i),Eventually.of_forall
    (axis_deriv (hf.differentiable two_ne_zero) x i),?_⟩
  simpa only [zero_smul,add_zero] using
    axis_deriv ((OrderedPhase.Newton.contDiff_slope hf i).differentiable one_ne_zero) x i 0

theorem local_compare (hf : Continuous f) (hM : 0 < M) (hr : 0 < r)
    (ht : ∀ z, dist z y < r → TraceAt f z 0)
    (hb : ∀ z, dist z y = r → |f z| ≤ M)
    (hx : dist x y ≤ r) (hi : y i ≤ x i) :
    f x - f (reflect i y x) ≤ (M + M) * cap i y r x := by
  have he (z : Space) : dist (reflect i y z) y = dist z y := by
    simpa only [reflect_fixed (show y i = y i from rfl)] using reflect_dist i y z y
  let g := fun z => f z - f (reflect i y z) - (M+M)*cap i y r z
  apply sub_nonpos.mp
  refine maximum (f := g) (S := ∅) ?_ (by simp) ?_ ?_ ?_ (by simp) hi hx
  · exact fun z _ => (hf.continuousAt.sub
      (hf.comp (reflect_isometry i y).continuous).continuousAt).sub
        ((cap_cont i y r).continuousAt.const_mul _)
  · intro z _ hz
    unfold g
    apply sub_nonpos.mpr
    rw [reflect_fixed hz,sub_self]
    exact mul_nonneg (by positivity) (cap_face hz _)
  · intro z _ hz hd
    apply sub_nonpos.mpr
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity : 0 ≤ M+M) (cap_sphere hz hd hr))
    rw [sub_eq_add_neg]
    exact add_le_add ((le_abs_self _).trans (hb _ hd))
      ((neg_le_abs _).trans (hb _ ((he z).trans hd)))
  · intro z _ _ hd
    have hu := ht (reflect i y z) (by rwa [he])
    refine ⟨_,?_,((ht z hd).sub hu.reflect).sub ((cap_trace i y r z).scale (M+M))⟩
    rw [sub_zero,zero_sub]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity)
      (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (inv_pos.mpr hr))))

theorem slope_upper (hf : ContDiff ℝ 2 f) (hM : 0 < M) (hr : 0 < r)
    (ht : ∀ z, dist z y < r → TraceAt f z 0)
    (hb : ∀ z, dist z y = r → |f z| ≤ M) (i : Fin 3) :
    OrderedPhase.Newton.slope f i y ≤ 4*M/r := by
  have hp : HasDerivAt (fun t : ℝ => f (y + t • basis i)) (slope f i y) 0 :=
    (hf.differentiable two_ne_zero y).hasFDerivAt.hasLineDerivAt _
  have hn : HasDerivAt (fun t : ℝ => f (y + t • (-basis i))) (-(slope f i y)) 0 := by
    simpa only [HasLineDerivAt,map_neg] using!
      (hf.differentiable two_ne_zero y).hasFDerivAt.hasLineDerivAt (-basis i)
  have hu : slope f i y - -(slope f i y) ≤ 8*M/r := by
    refine le_of_tendsto (hp.sub hn).tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t h
    have h₁ : dist (y + t • basis i) y = t := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,basis_unit,
        Real.norm_eq_abs,abs_of_pos h.1,mul_one]
    have h₂ : (y + t • basis i) i = y i + t := by simp [basis]
    have h₃ := local_compare hf.continuous hM hr ht hb (h₁.le.trans h.2.le)
      (show y i ≤ (y + t • basis i) i from by rw [h₂]; exact le_add_of_nonneg_right h.1.le)
    rw [reflect_line,reflect_fixed (show y i = y i from rfl),ite_eq_left rfl,neg_smul,
      cap,h₁,h₂,add_sub_cancel_left] at h₃
    simp only [smul_eq_mul,Pi.sub_apply,zero_add,zero_smul,neg_zero,add_zero,sub_self,sub_zero,smul_neg]
    rw [inv_mul_le_iff₀ h.1,div_eq_mul_inv]
    refine h₃.trans ?_
    have hz : 0 ≤ M * (r⁻¹)^2 * t^2 := by positivity
    linarith only [hz]
  rw [div_eq_mul_inv] at hu ⊢
  linarith

theorem slope_bound (hf : ContDiff ℝ 2 f) (hM : 0 < M) (hr : 0 < r)
    (ht : ∀ z, dist z y < r → TraceAt f z 0)
    (hb : ∀ z, dist z y = r → |f z| ≤ M) (i : Fin 3) :
    |OrderedPhase.Newton.slope f i y| ≤ 4*M/r := by
  have hn : ∀ z, dist z y < r → TraceAt (fun x => -f x) z 0 := fun z hz => by
    simpa only [zero_sub,sub_zero] using (TraceAt.const z 0).sub (ht z hz)
  have hu := slope_upper hf.neg hM hr hn (fun z hz => by rw [abs_neg]; exact hb z hz) i
  rw [OrderedPhase.Newton.slope,fderiv_fun_neg,neg_apply] at hu
  exact abs_le.mpr ⟨neg_le.mp hu,slope_upper hf hM hr ht hb i⟩

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
