module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Pair

/-! The killed kernel of a test potential satisfies both mark identities. A twofold product of the kernel is finite off the diagonal for every bounded rate of bounded support, which upgrades the second identity from almost every end point to all of them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction

variable {U : Space → ℝ≥0∞} {w : Space → ℝ≥0∞} {v b : Space → ℝ} {x y z : Space} {t : ℝ}
  {M : ℝ≥0∞}

/-- A measurable rate bounded by M and vanishing outside the ball of radius t. -/
structure Small (w : Space → ℝ≥0∞) (M : ℝ≥0∞) (t : ℝ) : Prop where
  measurable : Measurable w
  finite : M ≠ ∞
  le : ∀ z, w z ≤ M
  zero : ∀ z, z ∉ ball (0:Space) t → w z = 0

theorem Small.potential (hw : Small w M t) (h : Green U) (x : Space) :
    (∫⁻ z, U (z-x) * w z) ≤ M * mass U t := by
  have hu : Measurable fun z => U (z-x) := h.continuous.measurable.comp (measurable_id.sub_const x)
  calc (∫⁻ z, U (z-x) * w z) = ∫⁻ z in ball 0 t, U (z-x) * w z :=
        (setLIntegral_eq_of_support_subset fun z hz => by
          by_contra hn
          exact hz (by simp [hw.zero z hn])).symm
    _ ≤ ∫⁻ z in ball 0 t, M * U (z-x) := by
        refine lintegral_mono fun z => ?_
        rw [mul_comm M]
        exact mul_le_mul_right (hw.le z) _
    _ ≤ M * mass U t := by
        rw [lintegral_const_mul _ hu]
        exact mul_le_mul_right (h.mass_translate 0 x t) _

/-- Two free steps through a small rate have a finite density off the diagonal. -/
theorem Small.two_steps (hw : Small w M t) (h : Green U) (hn : x ≠ y) :
    comp w (free U) (free U) x y ≠ ∞ := by
  let e : Space := (2:ℝ)⁻¹ • (x-y)
  have he : e ≠ 0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr hn)
  have hne : ‖e‖ = ‖x-y‖/2 := by rw [norm_smul,norm_inv,Real.norm_ofNat]; ring
  have hx : Measurable fun z => U (z-x) * w z :=
    (h.continuous.measurable.comp (measurable_id.sub_const x)).mul hw.measurable
  have hp (z : Space) : U (x-z) * w z * U (z-y) ≤ U e * (U (z-x) * w z + U (z-y) * w z) := by
    have ht : ‖x-y‖ ≤ ‖x-z‖ + ‖z-y‖ := norm_sub_le_norm_sub_add_norm_sub x z y
    rcases le_total ‖e‖ ‖x-z‖ with h₁|h₁
    · calc _ ≤ U e * w z * U (z-y) := mul_le_mul_left (mul_le_mul_left (h.antitone h₁) _) _
        _ = U e * (U (z-y) * w z) := by ring
        _ ≤ _ := mul_le_mul_right le_add_self _
    · have h₂ : ‖e‖ ≤ ‖z-y‖ := by rw [hne] at h₁ ⊢; linarith
      calc _ ≤ U (x-z) * w z * U e := mul_le_mul_right (h.antitone h₂) _
        _ = U e * (U (z-x) * w z) := by rw [h.swap x z]; ring
        _ ≤ _ := mul_le_mul_right le_self_add _
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hp)
  rw [lintegral_const_mul' _ _ (h.finite e he),lintegral_add_left hx]
  exact ENNReal.mul_ne_top (h.finite e he) (ENNReal.add_ne_top.mpr
    ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top hw.finite (h.mass_finite t)) (hw.potential h x),
      ne_top_of_le_ne_top (ENNReal.mul_ne_top hw.finite (h.mass_finite t)) (hw.potential h y)⟩)

/-- The extended valued rate of a test potential. -/
def rate (v : Space → ℝ) (z : Space) : ℝ≥0∞ := ENNReal.ofReal (v z)

theorem Test.small (hv : Test v) : ∃ M t, Small (rate v) M t := by
  obtain ⟨C,hC⟩ := hv.bounded
  obtain ⟨t,ht⟩ := hv.outside
  exact ⟨ENNReal.ofReal C,t,hv.continuous.measurable.ennreal_ofReal,ENNReal.ofReal_ne_top,
    fun z => ENNReal.ofReal_le_ofReal (hC z),fun z hz => by rw [rate,ht z hz,ENNReal.ofReal_zero]⟩

variable (hv : Test v) (h : Green U)

theorem Test.kill_uncurry : Measurable (Function.uncurry (hv.kill h)) := hv.kill_measurable h

variable (hB : Bridged U v)
include hB

theorem Test.before_test (hb : Test b) (x : Space) :
    (∫⁻ y, comp (rate v) (free U) (hv.kill h) x y * ENNReal.ofReal (b y)) =
      ENNReal.ofReal (hv.step h (hv.res h (hb.pot h)) x) := by
  have hm : Measurable fun y => ENNReal.ofReal (b y) := hb.continuous.measurable.ennreal_ofReal
  have hr : Measurable (rate v) := hv.continuous.measurable.ennreal_ofReal
  have hk := hv.kill_uncurry h
  have hu := h.free_measurable
  obtain ⟨hc,he⟩ := hv.step_pot h (hv.res h (hb.pot h)) (fun z => (hv.res_pot h hB hb z).1)
  rw [he,← hc.pot_lintegral h x]
  have hs (y : Space) : comp (rate v) (free U) (hv.kill h) x y * ENNReal.ofReal (b y) =
      ∫⁻ z, U (x-z) * rate v z * (hv.kill h z y * ENNReal.ofReal (b y)) := by
    rw [comp,← lintegral_mul_const _ (link_measurable hr hu hk x y)]
    exact lintegral_congr fun z => mul_assoc _ _ _
  simp_rw [hs]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun z => ?_
    have hz : Measurable fun y => hv.kill h z y * ENNReal.ofReal (b y) :=
      (hv.kill_section_measurable h z).mul hm
    rw [lintegral_const_mul _ hz,hv.kill_test h hB hb z,
      ENNReal.ofReal_mul (hv.nonneg z),rate]
    ring
  · refine Measurable.aemeasurable ?_
    exact (((left_section hu x).comp measurable_snd).mul (hr.comp measurable_snd)).mul
      ((hk.comp (measurable_snd.prodMk measurable_fst)).mul (hm.comp measurable_fst))

theorem Test.before_ae (x : Space) :
    ∀ᵐ y, comp (rate v) (free U) (hv.kill h) x y = hv.lost h x y := by
  have hr : Measurable (rate v) := hv.continuous.measurable.ennreal_ofReal
  refine ae_eq_of_tests
    (left_section (comp_measurable hr h.free_measurable (hv.kill_uncurry h)) x)
    (hv.lost_section_measurable h x) (fun b hb => ?_) fun b hb => ?_
  · refine (hv.before_test h hB hb x).trans ((hv.lost_test h hB hb x).trans ?_).symm
    exact congrArg (fun f : Space →ᵇ ℝ => ENNReal.ofReal (f x)) (hv.res_comm h hB (hb.pot h))
  · exact ne_of_eq_of_ne (hv.lost_test h hB hb x) ENNReal.ofReal_ne_top

/-- The killed kernel of a test potential. -/
theorem Test.killed : Killed U (rate v) (hv.kill h) := by
  have hr : Measurable (rate v) := hv.continuous.measurable.ennreal_ofReal
  have hk := hv.kill_uncurry h
  have hu := h.free_measurable
  have hR (x y : Space) : hv.kill h x y + comp (rate v) (hv.kill h) (free U) x y = U (x-y) :=
    (congrArg (_ + ·) (hv.lost_eq h hB x y).symm).trans (hv.kill_add_lost h hB x y)
  have hd (x : Space) : hv.kill h x x = ∞ := by rw [Test.kill,ite_eq_left rfl]
  refine ⟨hk,hd,hR,fun x y => ?_⟩
  rcases eq_or_ne x y with rfl|hn
  · rw [hd,top_add,sub_self,h.origin]
  obtain ⟨M,t,hs⟩ := hv.small
  have hf := hs.two_steps h hn
  let K := comp (rate v) (free U) (hv.kill h)
  let L := comp (rate v) (hv.kill h) (free U)
  have hK : K x y + comp (rate v) K (free U) x y = comp (rate v) (free U) (free U) x y := by
    rw [comp_assoc hr hr hu hk hu,← comp_add_right hr hk hu]
    exact lintegral_congr fun z => congrArg (_ * ·) (hR z y)
  have hL : L x y + comp (rate v) L (free U) x y = comp (rate v) (free U) (free U) x y := by
    rw [← comp_add_left hr hk hu]
    exact lintegral_congr fun z => congrArg (· * rate v z * U (z-y)) (hR x z)
  have he : comp (rate v) K (free U) x y = comp (rate v) L (free U) x y := by
    refine lintegral_congr_ae ?_
    filter_upwards [hv.before_ae h hB x] with z hz
    exact congrArg (· * rate v z * U (z-y)) (hz.trans (hv.lost_eq h hB x z))
  have hKL : K x y = L x y := by
    refine (ENNReal.add_left_inj (a := comp (rate v) L (free U) x y) ?_).mp ?_
    · exact ne_top_of_le_ne_top hf (le_add_self.trans_eq hL)
    · rw [hL,← hK,he]
  change hv.kill h x y + K x y = _
  rw [hKL]
  exact hR x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
