module

public import UniqueCFT.Analysis.Rigidity.Primitive
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The infinitesimal chord comparison yields an integral bound on the whole
segment. The potential need only be continuous there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Filter Set MeasureTheory UniqueCFT.Rigidity
open scoped Topology

private theorem sub_le_integral_of_slope {u g : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hs : ∀ t ∈ Ico (0:ℝ) 1, ∀ r > g t, ∀ᶠ s in 𝓝[>] t, slope u t s < r) :
    u 1 - u 0 ≤ ∫ t in (0:ℝ)..1, g t := by
  let B (s : ℝ) := ∫ t in (0:ℝ)..s, g t
  have hB (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivWithinAt B (g t) (Icc 0 1) t := by
    have := Fact.mk ht
    apply intervalIntegral.integral_hasDerivWithinAt_right
    · exact (hg.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
    · exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
    · exact hg t ht
  have hb : ContinuousOn B (Icc 0 1) := fun t ht => (hB t ht).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      HasDerivWithinAt (fun s => B s + u 0) (g t) (Ici t) t :=
    ((hB t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)).add_const _
  exact sub_le_iff_le_add.mpr
    (image_le_of_liminf_slope_right_le_deriv_boundary hu
      (show u 0 ≤ B 0 + u 0 by simp [B]) (hb.add continuousOn_const) hd
      (fun t ht r hr => (hs t ht r hr).frequently) (right_mem_Icc.mpr zero_le_one))

private theorem error_le_integral {u g m : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hm : ContinuousOn m (Icc 0 1))
    (hs : ∀ t ∈ Ico (0:ℝ) 1, ∀ r > m t, ∀ᶠ s in 𝓝[>] t, |slope u t s - g t| < r) :
    |u 1 - u 0 - ∫ t in (0:ℝ)..1, g t| ≤ ∫ t in (0:ℝ)..1, m t := by
  have hi := hg.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hj := hm.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hup : u 1 - u 0 ≤ ∫ t in (0:ℝ)..1, g t + m t := by
    apply sub_le_integral_of_slope hu (hg.fun_add hm)
    intro t ht r hr
    filter_upwards [hs t ht (r - g t) (by linarith only [hr])] with s h
    linarith only [(abs_lt.mp h).2]
  have hlo : -u 1 - -u 0 ≤ ∫ t in (0:ℝ)..1, -g t + m t := by
    apply sub_le_integral_of_slope hu.fun_neg (hg.fun_neg.fun_add hm)
    intro t ht r hr
    filter_upwards [hs t ht (r + g t) (by linarith only [hr])] with s h
    rw [slope_neg]
    linarith only [(abs_lt.mp h).1]
  rw [intervalIntegral.integral_add hi hj] at hup
  rw [intervalIntegral.integral_add
    (show IntervalIntegrable (fun x => -g x) volume 0 1 from hi.neg) hj,
    intervalIntegral.integral_neg] at hlo
  rw [abs_le]
  constructor <;> linarith only [hup,hlo]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v U w : E → ℝ} {ω : Form E} {C : ℝ}

private theorem slope_on_segment
    (h : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ δ →
      |U y-U x-edge ω x y| ≤ C*(w x+w y)*(v x+v y+ε)*‖y-x‖)
    (hw : Continuous w) {x d : E}
    {z : ℝ → E} (hz : ∀ t, z t = x + t • d)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, z t ∈ S)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    (hv : ContinuousAt (fun s => v (z s)) t)
    (hg : ContinuousAt (fun s => ω (z s) d) t)
    {r : ℝ} (hr : 4*C*w (z t)*v (z t)*‖d‖ < r) :
    ∀ᶠ s in 𝓝[>] t, |slope (U ∘ z) t s - ω (z t) d| < r := by
  have hc : Continuous z := by rw [funext hz]; fun_prop
  let g (s : ℝ) := ω (z s) d
  let R (ε s : ℝ) := C * (w (z t) + w (z s)) * (v (z t) + v (z s) + ε) * ‖d‖ +
    |(g t + g s) / 2 - g t|
  have hR : R 0 t < r := by
    have he : (g t + g t) / 2 - g t = 0 := by ring
    simpa only [R,he,abs_zero,add_zero] using
      (show C*(w (z t)+w (z t))*(v (z t)+v (z t))*‖d‖ < r by linarith only [hr])
  have he : ContinuousAt (fun ε => R ε t) 0 := by unfold R; fun_prop
  obtain ⟨ε,hε,hε'⟩ := ((show ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e from self_mem_nhdsWithin).and
    (he.continuousWithinAt.tendsto.eventually (gt_mem_nhds hR))).exists
  obtain ⟨δ,hδ,hclose⟩ := h ε hε
  have hR' : ContinuousAt (R ε) t := by
    change ContinuousAt g t at hg
    exact (((continuousAt_const.mul (continuousAt_const.add (hw.comp hc).continuousAt)).mul
      ((continuousAt_const.add hv).add continuousAt_const)).mul continuousAt_const).add
      (((continuousAt_const.add hg).div_const 2).sub continuousAt_const).abs
  have hd : ∀ᶠ s in 𝓝[>] t, ‖z s-z t‖ ≤ δ := by
    have hl : ContinuousAt (fun s => ‖z s-z t‖) t := by fun_prop
    exact hl.continuousWithinAt.tendsto.eventually
      (ge_mem_nhds (by simpa only [sub_self,norm_zero] using hδ))
  filter_upwards [hd,Icc_mem_nhdsGT_of_mem ht,self_mem_nhdsWithin,
    hR'.continuousWithinAt.tendsto.eventually (gt_mem_nhds hε')] with s hs hs' hst hR''
  have hp : 0 < s-t := sub_pos.mpr hst
  have hdiff : z s - z t = (s-t) • d := by rw [hz,hz,add_sub_add_left_eq_sub,sub_smul]
  have hedge : edge ω (z t) (z s) = (s-t)*((g t+g s)/2) := by
    rw [edge,hdiff,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold g
    ring
  have he := hclose _ (hm t (mem_Icc_of_Ico ht)) _ (hm s hs') hs
  rw [hedge,hdiff,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at he
  refine lt_of_le_of_lt ((abs_sub_le _ ((g t+g s)/2) (g t)).trans
    (add_le_add_left ?_ _)) hR''
  rw [slope_def_field,div_sub' hp.ne',abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr (he.trans_eq (by ring))

/-- A continuous weight on the two endpoints becomes a density on the segment. -/
theorem integral_of_chord_control
    (h : ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖ ≤ δ →
      |U y-U x-edge ω x y| ≤ C*(w x+w y)*(v x+v y+ε)*‖y-x‖)
    (hw : Continuous w) {x y : E}
    (hb : ∀ t ∈ Icc (0:ℝ) 1, let z := x + t • (y-x)
      z ∈ S ∧ ContinuousAt U z ∧ ContinuousAt v z ∧ ContinuousAt ω z) :
    |U y - U x - ∫ t in (0:ℝ)..1, ω (x + t • (y-x)) (y-x)| ≤
      4*C * (∫ t in (0:ℝ)..1, w (x + t • (y-x)) * v (x + t • (y-x))) * ‖y-x‖ := by
  let z (t : ℝ) := x + t • (y-x)
  let g (t : ℝ) := ω (z t) (y-x)
  let m (t : ℝ) := 4*C*w (z t)*v (z t)*‖y-x‖
  have hz : Continuous z := by unfold z; fun_prop
  have hu : ContinuousOn (U ∘ z) (Icc 0 1) := fun t ht =>
    ((hb t ht).2.1.comp (f := z) (x := t) hz.continuousAt).continuousWithinAt
  have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContinuousAt g t :=
    ((hb t ht).2.2.2.comp (f := z) (x := t) hz.continuousAt).clm_apply continuousAt_const
  have hv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ContinuousAt (fun s => v (z s)) t :=
    (hb t ht).2.2.1.comp (f := z) (x := t) hz.continuousAt
  have hm : ContinuousOn m (Icc 0 1) := by
    intro t ht
    exact (((continuousAt_const.mul (hw.comp hz).continuousAt).mul
      (hv t ht)).mul continuousAt_const).continuousWithinAt
  have he := error_le_integral hu (continuousOn_of_forall_continuousAt hg) hm
    (fun t ht _ hr => slope_on_segment h hw (x := x) (d := y-x) (z := z) (fun _ => rfl)
      (fun s hs => (hb s hs).1) ht (hv t (mem_Icc_of_Ico ht)) (hg t (mem_Icc_of_Ico ht)) hr)
  have hm' : (∫ t in (0:ℝ)..1, m t) =
      4*C * (∫ t in (0:ℝ)..1, w (z t) * v (z t)) * ‖y-x‖ := by
    unfold m
    rw [intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    simp only [mul_assoc]
  rw [hm', Function.comp_apply, Function.comp_apply, show z 0 = x by simp [z],
    show z 1 = y by simp [z]] at he
  exact he

/-- The norm factor outside the interval integral converts parameter measure
to arclength. The weight inside measures distance to the chart origin. -/
theorem integral_of_primitive (h : Primitive S v ω U C) {x y : E}
    (hb : ∀ t ∈ Icc (0:ℝ) 1, let z := x + t • (y-x)
      z ∈ S ∧ ContinuousAt U z ∧ ContinuousAt v z ∧ ContinuousAt ω z) :
    |U y - U x - ∫ t in (0:ℝ)..1, ω (x + t • (y-x)) (y-x)| ≤
      4*C * (∫ t in (0:ℝ)..1, ‖x + t • (y-x)‖ * v (x + t • (y-x))) * ‖y-x‖ := by
  exact integral_of_chord_control (w := fun x => ‖x‖) h.close continuous_norm hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
end
