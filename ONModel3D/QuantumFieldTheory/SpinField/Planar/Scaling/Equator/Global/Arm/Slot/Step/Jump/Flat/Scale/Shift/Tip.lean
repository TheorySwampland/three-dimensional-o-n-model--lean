module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Shift.Row
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Recenter the terminal half of the strip by its distance from
the moving end. The bound is integrable on the entire half line
and independent of the terminal length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift

open Set MeasureTheory Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {M K A P N c ε : ℝ}
    {H : ℝ → ℝ → ℝ} {E : ℝ → ℝ}

/-- A signed reading between the two endpoints and its limiting profile. -/
structure Data (S : Finset Sweep.Site → ℝ) (A : ℝ)
    (H : ℝ → ℝ → ℝ) (E : ℝ → ℝ) : Prop where
  hm : Measurable (Function.uncurry H)
  em : Measurable E
  bound : ∀ N v : ℝ, 10*A ≤ N → v ∈ Ioo (2*A) N →
    |H N v| ≤ Erase.B S (min v (N-v)/2)
  limit : ∀ᵐ p ∂volume.restrict (Ioi (0:ℝ)),
    Tendsto (fun N => H N (N-p)) atTop (𝓝 (E p))

def cap (S : Finset Sweep.Site → ℝ) (x : ℝ) := Erase.B S (x/2)

def remainder (H : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (N p : ℝ) :=
  (Ioo 0 (N/2)).indicator (fun y => |H N (N-y) - E y|) p

def tip (H : ℝ → ℝ → ℝ) (E : ℝ → ℝ) (N : ℝ) :=
  ∫ p in Ioi (0:ℝ), remainder H E N p

variable (hs : StripEntropy S M) (he : ExteriorDecay S) (hK : 0 ≤ K)
    (hh : Step.HalfBound S K) (ha : 0 < A) (h : Data S A H E)

include hs he hK hh in
theorem cap_integrable : IntegrableOn (cap S) (Ioi 0) := by
  have hi := Erase.integrable_B hs he hK hh
  unfold cap
  simpa only [one_div,div_eq_inv_mul,mul_one] using
    (integrableOn_Ioi_comp_mul_left_iff (Erase.B S) 0
      (by norm_num : 0 < (1/2:ℝ))).mpr (by rwa [mul_zero])

theorem cap_mass (S : Finset Sweep.Site → ℝ) (a : ℝ) :
    (∫ x in Ioi a, cap S x) = 2 * Erase.tail S (a/2) := by
  unfold cap Erase.tail
  simp_rw [div_eq_inv_mul]
  have he := integral_comp_mul_left_Ioi' (Erase.B S) a (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [smul_eq_mul] at he
  linarith only [he]

include h in
theorem Data.measurable (N : ℝ) : Measurable (H N) :=
  h.hm.comp (measurable_const.prodMk measurable_id')

include h in
theorem Data.measurable_residual : Measurable (Function.uncurry (residual H E)) :=
  h.hm.sub (h.em.comp (measurable_fst.sub measurable_snd))

include h in
theorem Data.terminal (hn : 10*A ≤ N) (ha : 0 < A) {p : ℝ} (hp : p ∈ Ioo 0 (N/2)) :
    |H N (N-p)| ≤ cap S p := by
  have hp' : N-p ∈ Ioo (2*A) N :=
    ⟨by linarith only [hn,ha,hp.2],sub_lt_self _ hp.1⟩
  have ht := h.bound _ _ hn hp'
  rw [sub_sub_cancel,min_eq_right (by linarith only [hp.2] : p ≤ N-p)] at ht
  exact ht

include h ha in
theorem Data.limit_le : ∀ᵐ p ∂volume.restrict (Ioi (0:ℝ)), |E p| ≤ cap S p := by
  filter_upwards [h.limit, ae_restrict_mem measurableSet_Ioi] with p hp hp'
  refine le_of_tendsto hp.abs ?_
  filter_upwards [eventually_ge_atTop (10*A),eventually_gt_atTop (2*p)] with N hn hu
  exact h.terminal hn ha ⟨hp',by linarith only [hu]⟩

include h in
theorem Data.remainder_measurable (N : ℝ) : Measurable (remainder H E N) :=
  ((continuous_abs.measurable.comp (((h.measurable N).comp
    ((measurable_const (a := N)).sub measurable_id')).sub h.em)).indicator measurableSet_Ioo)

include hs he ha h in
theorem Data.dominate (hn : 10*A ≤ N) :
    ∀ᵐ p ∂volume.restrict (Ioi (0:ℝ)), ‖remainder H E N p‖ ≤ 2 * cap S p := by
  filter_upwards [h.limit_le ha] with p hp
  unfold remainder
  by_cases ht : p ∈ Ioo 0 (N/2)
  · rw [indicator_of_mem ht,Real.norm_eq_abs,abs_abs,two_mul]
    exact (abs_sub _ _).trans (add_le_add (h.terminal hn ha ht) hp)
  rw [indicator_of_notMem ht,norm_zero]
  exact mul_nonneg zero_le_two (Erase.B_nonneg hs he _)

include hs he hK hh ha h in
theorem Data.tip_limit : Tendsto (tip H E) atTop (𝓝 0) := by
  rw [show (0:ℝ) = ∫ _p in Ioi (0:ℝ), (0:ℝ) by simp]
  apply tendsto_integral_filter_of_dominated_convergence (F := remainder H E)
    (μ := volume.restrict (Ioi 0)) (fun p => 2 * cap S p)
  · exact .of_forall fun _ => (h.remainder_measurable _).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (10*A)] with N hn
    exact h.dominate hs he ha hn
  · exact (cap_integrable hs he hK hh).const_mul _
  filter_upwards [h.limit, ae_restrict_mem measurableSet_Ioi] with p hp hp'
  have ht := (hp.sub_const (E p)).abs
  rw [sub_self,abs_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (2*p)] with N hn
  exact (indicator_of_mem (show p ∈ Ioo 0 (N/2) from
    ⟨hp',by linarith only [hn]⟩) (fun y => |H N (N-y) - E y|)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Shift
end
