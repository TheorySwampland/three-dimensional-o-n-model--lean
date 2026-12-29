module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip.Angle
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-! A strict drop in the log-frequency profile can be tested by
a product of two continuous local functions on the opposite edge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Filter MeasureTheory Set Strip
open scoped Topology

theorem top_continuous {c r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (he : c ≠ r) :
    ContinuousAt (fun x : ℝ × ℝ => top x.1 x.2) (c,r) := by
  simp_rw [top_split]
  have hl : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have hz : r ≠ 0 := hr.1.ne'
  have hu : c - r ≠ 0 := sub_ne_zero.mpr he
  exact (((continuousAt_const.sub continuousAt_snd).log hl).add
    (continuousAt_snd.log hz)).sub
    (continuousAt_const.mul ((continuousAt_fst.sub continuousAt_snd).log hu))

theorem drop {Z : ℝ → ℝ} (hc : Continuous Z) (hm : ∀ v, Z v ≤ Z 0)
    {v : ℝ} (hv : Z v < Z 0) :
    ∃ G H : ℝ → ℝ, Integrable G angle ∧ 0 < ∫ c, G c ∂angle ∧
      Continuous H ∧ H 0 = 0 ∧ H 1 = 0 ∧ (0 < ∫ r in Ioo (0:ℝ) 1, H r) ∧
      ∀ c r : ℝ, Z (top c r) ≤ Z 0 - G c * H r := by
  obtain ⟨r,hr,he⟩ := top_surjective v
  have hr₀ : r ∈ Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) < 1/2).trans hr.1,hr.2⟩
  obtain ⟨a,ha,ha'⟩ := exists_between hv
  have hL : ∀ᶠ x : ℝ × ℝ in 𝓝 (1/2,r), Z (top x.1 x.2) < a :=
    (hc.continuousAt.comp (top_continuous hr₀ hr.1.ne)).tendsto.eventually_lt_const
      (by simpa only [Function.comp_apply,he] using ha)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hL
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨e,hE,he'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hV (isOpen_Ioo.mem_nhds hr₀))
  let g : ContDiffBump ((1:ℝ)/2) := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
  let H : ContDiffBump r := ⟨e/2,e,half_pos hE,half_lt_self hE⟩
  have hg : Function.support g ⊆ U := g.support_eq ▸ hu
  have hh : Function.support H ⊆ V ∩ Ioo (0:ℝ) 1 := H.support_eq ▸ he'
  have ht : ∀ y ∉ Ioo (0:ℝ) 1, H y = 0 :=
    fun y hy => not_ne_iff.mp fun hn => hy (hh hn).2
  have hi : Integrable g angle := g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  refine ⟨fun c => (Z 0 - a)*g c,H,hi.const_mul _,?_,H.continuous,
    ht 0 (by simp),ht 1 (by simp),?_,?_⟩
  · rw [integral_const_mul]
    refine mul_pos (sub_pos.mpr ha') ((integral_pos_iff_support_of_nonneg g.nonneg' hi).mpr ?_)
    rw [g.support_eq]
    exact angle_pos (by constructor <;> norm_num) (Metric.ball_mem_nhds _ hd)
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero ht]
    exact H.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      H.hasCompactSupport H.nonneg' (H.pos_of_mem_ball (Metric.mem_ball_self hE)).ne'
  intro x y
  by_cases hx : g x = 0
  · simpa only [hx,mul_zero,zero_mul,sub_zero] using hm (top x y)
  by_cases hy : H y = 0
  · simpa only [hy,mul_zero,sub_zero] using hm (top x y)
  have hlt : Z (top x y) < a := hUV (show (x,y) ∈ U ×ˢ V from ⟨hg hx,(hh hy).1⟩)
  have hle := mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr ha'.le) (g.nonneg' x))
    (H.le_one (x := y))
  linarith only [hlt,hle,mul_le_of_le_one_right (sub_nonneg.mpr ha'.le) (g.le_one (x := x))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
