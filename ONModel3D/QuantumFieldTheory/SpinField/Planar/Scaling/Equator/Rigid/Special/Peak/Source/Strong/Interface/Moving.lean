module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Interface.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from the compact annulus to moving parameters using
the uniform omitted-direction cost and the joint separated limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

open Peak.Curvature (response)
open Cap (outside outside_measurable separated localized annular slope slope_measurable)

variable {F : PairField} {D : ℝ → Point 2 → ℝ} {d U s ε δ : ℝ}
    (hp : WeakPair (constantKernel F) D d U) (hr : Reflects F d) (h : Cap.Variation F d)

include hp hr h

theorem WeakPair.approx (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ ρ > 0,
      dist (annular F d s ε n ρ) (separated F d s ρ ε) < δ := by
  let T := s ^ (-(d / 2))
  have hT : 0 < T := rpow_pos_of_pos hs _
  obtain ⟨G,hi,hl,he⟩ := h.outside_bound hT hε
  have ht := hl.const_mul (s ^ (3 / 2 : ℝ))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hδ] with n hn ρ hρ
  obtain ⟨ha,hb⟩ := hp.control hr hT hρ ε
  have h₁ := ((hp.slope hT).1.const_mul (-d * T)).mono ha hb
  have hm := (outside_measurable ε).aestronglyMeasurable.mul
    (slope_measurable (h.plane _ hT _ hρ n) (h.section_measurable _ hT _ hρ n))
  have h₂ := (hi n).mono' (ha.sub hm) (he n ρ hρ)
  have h₃ : Integrable (fun z => outside ε z * Cap.slope F d T z (localized n ρ z)) := by
    refine (h₁.sub h₂).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply,sub_sub_cancel,Pi.mul_apply]
  rw [dist_comm,Real.dist_eq,separated,annular,← mul_sub,abs_mul,
    abs_of_pos (by positivity : 0 < s ^ (3 / 2 : ℝ)),← integral_sub h₁ h₃,← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (hi n) (he n ρ hρ))
    (by positivity)).trans_lt hn

theorem WeakPair.moving {u : Ultrafilter ℕ} {q : ℕ → ℝ → ℝ → ℝ}
    (ha : Cap.Matches u q F d) :
    Moving u q (response (sourceIntegral U (constantKernel F)) d) := by
  intro z hz y hy
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  have h₃ : 0 < δ/3 := by positivity
  obtain ⟨A,hA,B,hB,hv⟩ := eventually_prod_iff.mp
    (Metric.tendsto_nhds.mp (hp.limit hr hz.2) _ h₃)
  have hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨ε,he,hε,hs⟩ := (hA.and (hpos.and (ha z hz y hy _ h₃))).exists
  obtain ⟨n,hn,hc⟩ := (hs.and (hp.approx hr h hz.2 hε h₃)).exists
  obtain ⟨ρ,hf,hρ,hi⟩ := (hB.and (hpos.and hn)).exists
  filter_upwards [hi] with i hq
  refine (dist_triangle _ (annular F d z.2 ε n ρ) _).trans_lt ?_
  refine (add_lt_add hq ((dist_triangle _ (separated F d z.2 ρ ε) _).trans_lt
    (add_lt_add (hc ρ hρ) (hv he hf)))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
