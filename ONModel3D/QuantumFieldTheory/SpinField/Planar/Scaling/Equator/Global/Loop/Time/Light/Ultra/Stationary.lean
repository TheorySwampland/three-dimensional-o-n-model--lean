module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Flow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Compact
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.Linarith

/-! # One positive heat time determines the stationary vector -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set Complex
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-- A unit vector fixed at time `I` is fixed at every time in the closed upper half-plane. -/
theorem stationary (D : Flow E) (U : Ultrafilter ι) {x : sections E}
    (hx : ‖vector U x‖ = 1) (hf : D.evolution U I (vector U x) = vector U x)
    {z : ℂ} (hz : 0 ≤ z.im) : D.evolution U z (vector U x) = vector U x := by
  let f (i : ι) (w : ℂ) := ⟪x.val i,D.T i w (x.val i)⟫_ℂ
  let F (w : ℂ) := ⟪vector U x,D.evolution U w (vector U x)⟫_ℂ
  let P : Set ℂ := {w : ℂ | 0 < w.im}
  have ho : IsOpen P := isOpen_lt continuous_const continuous_im
  have hc : Convex ℝ P := convex_halfSpace_gt Complex.imCLM.isLinear 0
  have he (i : ι) : Differentiable ℂ (f i) :=
    (innerSL ℂ (x.val i)).differentiable.comp
      ((ContinuousLinearMap.apply ℂ (E i) (x.val i)).differentiable.comp (D.entire i))
  obtain ⟨C,hC⟩ := x.property
  have hb : ∀ᶠ i in U, ∀ w : ℂ, 0 ≤ w.im → ‖f i w‖ ≤ |C| * |C| := by
    refine .of_forall fun i w hw => ?_
    have hi : ‖x.val i‖ ≤ |C| := (hC i).trans (le_abs_self C)
    have hv : ‖D.T i w (x.val i)‖ ≤ ‖x.val i‖ :=
      ((D.T i w).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (D.bound i w hw))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hi (hv.trans hi) (norm_nonneg _) (abs_nonneg _))
  have hl (w : ℂ) (hw : 0 < w.im) : Tendsto (fun i => f i w) U (𝓝 (F w)) := by
    exact (matrix_element U (D.time w) x x).congr fun i => by simp only [f,D.time_apply hw.le]
  have hu : TendstoLocallyUniformlyOn f F (U : Filter ι) P :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr fun K hKP hK =>
      Arc.uniform_of_bounded he (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hb hl K hK hKP
  have hd := hu.differentiableOn (.of_forall fun i => (he i).differentiableOn) ho
  have hI : F I = 1 := by
    change ⟪vector U x,D.evolution U I (vector U x)⟫_ℂ = 1
    rw [hf,inner_self_eq_norm_sq_to_K,hx]
    norm_num
  have hv (w : ℂ) (hw : 0 ≤ w.im) : ‖D.evolution U w (vector U x)‖ ≤ 1 :=
    ((D.evolution U w).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (D.evolution_bound U hw)).trans hx.le)
  have hm : IsMaxOn (norm ∘ F) P I := isMaxOn_iff.mpr fun w hw => by
    change ‖F w‖ ≤ ‖F I‖
    rw [hI,norm_one]
    exact (norm_inner_le_norm _ _).trans (by rw [hx,one_mul]; exact hv w (show 0 < w.im from hw).le)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hc.isPreconnected ho hd
    (show I ∈ P by simp [P]) hm
  have hfixed (w : ℂ) (hw : 0 < w.im) : D.evolution U w (vector U x) = vector U x := by
    have hF : F w = 1 := (hconst hw).trans hI
    have hn := hv w hw.le
    symm
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hsq := norm_sub_sq (𝕜 := ℂ) (vector U x) (D.evolution U w (vector U x))
    change _ = _ - 2 * RCLike.re (F w) + _ at hsq
    rw [hx,hF,RCLike.one_re] at hsq
    have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    exact le_antisymm (by nlinarith only [hsq,hn2]) (norm_nonneg _)
  have hp : 0 < (z+I).im := by rw [add_im,I_im]; exact add_pos_of_nonneg_of_pos hz zero_lt_one
  have h := hfixed (z+I) hp
  rw [D.evolution_add U hz (by simp)] at h
  change D.evolution U z (D.evolution U I (vector U x)) = _ at h
  rwa [hf] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
