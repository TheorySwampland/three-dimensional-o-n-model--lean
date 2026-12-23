module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Mark

/-! Killed kernels for bounded measurable rates on all of space. They decrease as the rate is cut off on larger balls. No mass escapes in the mark identity because the first mark has mass at most one and the free kernel vanishes at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

variable {U : Space → ℝ≥0∞} {w : Space → ℝ≥0∞} {A : Space → Space → ℝ≥0∞} {x y z : Space}
  {M : ℝ≥0∞} {t : ℝ}

/-- The rate cut off outside the ball of radius n. -/
def cutoff (w : Space → ℝ≥0∞) (n : ℕ) : Space → ℝ≥0∞ := (ball (0:Space) n).indicator w

theorem cutoff_small (hw : Measurable w) (hM : M ≠ ∞) (hle : ∀ z, w z ≤ M) (n : ℕ) :
    Small (cutoff w n) M n :=
  ⟨hw.indicator measurableSet_ball,hM,fun z => (indicator_le_self' (fun _ _ => zero_le) z).trans (hle z),
    fun _ hz => indicator_of_notMem hz _⟩

theorem cutoff_mono (w : Space → ℝ≥0∞) {n m : ℕ} (hn : n ≤ m) (z : Space) :
    cutoff w n z ≤ cutoff w m z :=
  indicator_le_indicator_of_subset (ball_subset_ball (by exact_mod_cast hn)) (fun _ => zero_le) z

theorem cutoff_tendsto (w : Space → ℝ≥0∞) (z : Space) :
    Tendsto (fun n => cutoff w n z) atTop (𝓝 (w z)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ‖z‖
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  refine (indicator_of_mem (mem_ball_zero_iff.mpr (hN.trans_le ?_)) _).symm
  exact_mod_cast hn

theorem liminf_le_const {f : ℕ → ℝ≥0∞} {c : ℝ≥0∞} (hf : ∀ n, f n ≤ c) : liminf f atTop ≤ c :=
  (liminf_le_liminf (Eventually.of_forall hf)).trans (liminf_const c).le

/-- Every bounded measurable rate has a killed kernel, whose first mark has mass at most one. -/
theorem exists_killed (h : Green U) (hP : ∀ v, Test v → Bridged U v) (hw : Measurable w)
    (hM : M ≠ ∞) (hle : ∀ z, w z ≤ M) :
    ∃ A, Killed U w A ∧ ∀ x, (∫⁻ z, A x z * w z) ≤ 1 := by
  have hs (n : ℕ) := cutoff_small hw hM hle n
  choose A hA using fun n => (hs n).exists_killed h hP
  have hu := h.free_measurable
  have hf {x y : Space} (hn : x ≠ y) := h.finite _ (sub_ne_zero.mpr hn)
  let L (x y : Space) : ℝ≥0∞ := ⨅ n, A n x y
  have ht (x y : Space) : Tendsto (fun n => A n x y) atTop (𝓝 (L x y)) :=
    tendsto_atTop_iInf fun n m hn => (hA n).antitone h (hA m) (hs n).measurable (hs m).measurable
      (cutoff_mono w hn) x y
  have hLm : Measurable (Function.uncurry L) := Measurable.iInf fun n => (hA n).measurable
  have hLd (x : Space) : L x x = ∞ := by simp only [L,(hA _).diagonal,iInf_const]
  have hLU (x y : Space) : L x y ≤ U (x-y) := (iInf_le _ 0).trans ((hA 0).le x y)
  have hLs (x y : Space) : L x y = L y x := by
    exact iInf_congr fun n => (hA n).symmetric h (hs n).measurable x y
  have hmark (n : ℕ) (x : Space) := (hA n).mark_le_one h (hs n) x
  have hp {x z : Space} (hz : z ≠ x) :
      Tendsto (fun n => A n x z * cutoff w n z) atTop (𝓝 (L x z * w z)) :=
    ENNReal.Tendsto.mul (ht x z) (.inr (ne_top_of_le_ne_top hM (hle z))) (cutoff_tendsto w z)
      (.inr (ne_top_of_le_ne_top (hf hz.symm) (hLU x z)))
  have hlink {x y z : Space} (hz : z ≠ x) (hy : z ≠ y) :
      Tendsto (fun n => A n x z * cutoff w n z * U (z-y)) atTop (𝓝 (L x z * w z * U (z-y))) :=
    ENNReal.Tendsto.mul_const (hp hz) (.inr (hf hy))
  have hR (x y : Space) : L x y + comp w L (free U) x y = U (x-y) := by
    rcases eq_or_ne x y with rfl|hn
    · rw [hLd,top_add,sub_self,h.origin]
    refine le_antisymm ?_ ?_
    · have hq : comp w L (free U) x y ≤ liminf (fun n => comp (cutoff w n) (A n) (free U) x y) atTop := by
        refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le fun n =>
          link_measurable (hs n).measurable (hA n).measurable hu x y)
        filter_upwards [ae_off x,ae_off y] with z hx hy
        exact (hlink hx hy).liminf_eq.symm.le
      have hk (n : ℕ) : comp (cutoff w n) (A n) (free U) x y ≤ U (x-y) - L x y := by
        refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (hf hn) (hLU x y)) ?_
        exact (add_le_add (iInf_le _ n) le_rfl).trans_eq ((hA n).right x y)
      have hb := hq.trans (liminf_le_const hk)
      calc _ ≤ L x y + (U (x-y) - L x y) := add_le_add le_rfl hb
        _ = _ := add_tsub_cancel_of_le (hLU x y)
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hv : Tendsto (fun z => U (z-y)) (cocompact Space) (𝓝 0) :=
        h.vanish.comp (Homeomorph.subRight y).isClosedEmbedding.tendsto_cocompact
      obtain ⟨R,hR⟩ := (hasBasis_cocompact.eventually_iff.mp
        (hv.eventually_le_const (show (0:ℝ≥0∞) < ε by exact_mod_cast hε)))
      obtain ⟨r,hr⟩ := hR.1.isBounded.subset_ball 0
      let b := ball (0:Space) r
      have hin : Tendsto (fun n => ∫⁻ z in b, A n x z * cutoff w n z * U (z-y)) atTop
          (𝓝 (∫⁻ z in b, L x z * w z * U (z-y))) := by
        let s : Space → ℝ≥0∞ := b.indicator fun _ => M
        have hS : Small s M r := ⟨measurable_const.indicator measurableSet_ball,hM,
          fun z => indicator_le_self' (fun _ _ => zero_le) z,fun _ hz => indicator_of_notMem hz _⟩
        refine tendsto_lintegral_of_dominated_convergence' (fun z => U (x-z) * s z * U (z-y))
          (fun n => (link_measurable (hs n).measurable (hA n).measurable hu x y).aemeasurable)
          (fun n => ?_) (ne_top_of_le_ne_top (hS.two_steps h hn) (setLIntegral_le_lintegral _ _)) ?_
        · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
          rw [show s z = M from indicator_of_mem hz _]
          exact mul_le_mul_left (mul_le_mul' ((hA n).le x z) ((hs n).le z)) _
        · filter_upwards [ae_restrict_of_ae (ae_off x),ae_restrict_of_ae (ae_off y)] with z hx hy
          exact hlink hx hy
      have hout (n : ℕ) : comp (cutoff w n) (A n) (free U) x y ≤
          (∫⁻ z in b, A n x z * cutoff w n z * U (z-y)) + ε := by
        have hm := link_measurable (hs n).measurable (hA n).measurable hu x y
        have hm' : Measurable fun z => A n x z * cutoff w n z :=
          (left_section (hA n).measurable x).mul (hs n).measurable
        rw [comp,← lintegral_add_compl _ (measurableSet_ball : MeasurableSet b)]
        refine add_le_add le_rfl ?_
        calc (∫⁻ z in bᶜ, A n x z * cutoff w n z * U (z-y)) ≤
              ∫⁻ z in bᶜ, A n x z * cutoff w n z * ε :=
              setLIntegral_mono (hm'.mul_const _) fun z hz =>
                mul_le_mul_right (hR.2 fun hK => hz (hr hK)) _
          _ ≤ (∫⁻ z, A n x z * cutoff w n z) * ε := by
              rw [lintegral_mul_const _ hm']
              exact mul_le_mul_left (setLIntegral_le_lintegral _ _) _
          _ ≤ ε := mul_le_of_le_one_left' (hmark n x)
      have hall := (ht x y).add (hin.add_const (ε:ℝ≥0∞))
      have hle := ge_of_tendsto' hall fun n =>
        ((hA n).right x y).symm.trans_le (add_le_add le_rfl (hout n))
      refine hle.trans ?_
      rw [← add_assoc]
      exact add_le_add (add_le_add le_rfl (setLIntegral_le_lintegral _ _)) le_rfl
  refine ⟨L,⟨hLm,hLd,hR,fun x y => ?_⟩,fun x => ?_⟩
  · rw [hLs x y,h.swap x y,← hR y x]
    congr 1
    refine lintegral_congr fun z => ?_
    rw [free,free,h.swap x z,hLs z y]
    ring
  · refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le fun n =>
      (left_section (hA n).measurable x).mul (hs n).measurable).trans
        (liminf_le_const fun n => hmark n x))
    filter_upwards [ae_off x] with z hz
    exact (hp hz).liminf_eq.symm.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
