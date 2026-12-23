module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Dense

/-! Killed kernels for every measurable rate that is bounded with bounded support. Almost sure approximation of the rate gives pointwise convergence of the kernels, and both mark identities pass to the limit by dominated convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

variable {U : Space → ℝ≥0∞} {w : Space → ℝ≥0∞} {M : ℝ≥0∞} {t : ℝ}

/-- Every bounded measurable rate of bounded support has a killed kernel. -/
theorem Small.exists_killed (hw : Small w M t) (h : Green U)
    (hP : ∀ v, Test v → Bridged U v) : ∃ A, Killed U w A := by
  obtain ⟨v,hv,hs,hl⟩ := hw.approximate
  let r (n : ℕ) := rate (v n)
  let A (n : ℕ) := (hv n).kill h
  have hA (n : ℕ) : Killed U (r n) (A n) := (hv n).killed h (hP _ (hv n))
  let e (n : ℕ) (x y : Space) := comp (gap (r n) w) (free U) (free U) x y
  have hu := h.free_measurable
  have hg (n : ℕ) := gap_measurable (hs n).measurable hw.measurable
  let s : Space → ℝ≥0∞ := (ball (0:Space) (|t|+2)).indicator fun _ => M
  have hS : Small s M (|t|+2) := ⟨measurable_const.indicator measurableSet_ball,hw.finite,
    fun z => indicator_le_self' (fun _ _ => zero_le) z,fun z hz => indicator_of_notMem hz _⟩
  have hrs (n : ℕ) (z : Space) : r n z ≤ s z := by
    by_cases hz : z ∈ ball (0:Space) (|t|+2)
    · rw [show s z = M from indicator_of_mem hz _]; exact (hs n).le z
    · rw [show r n z = 0 from (hs n).zero z hz]; exact zero_le
  have hws : ∀ᵐ z, w z ≤ s z := hl.mono fun z hz => le_of_tendsto' hz fun n => hrs n z
  have hc (n m : ℕ) (x y : Space) : A n x y ≤ A m x y + (e n x y + e m x y) := by
    have hm := (hv n).max (hv m)
    have hr (z : Space) : rate (fun z => max (v n z) (v m z)) z = max (r n z) (r m z) :=
      (ENNReal.ofReal_mono.map_max)
    refine ((hA n).compare h (hA m) (hm.killed h (hP _ hm)) (hs n).measurable (hs m).measurable
      hm.continuous.measurable.ennreal_ofReal (fun z => (le_max_left _ _).trans_eq (hr z).symm)
      (fun z => (le_max_right _ _).trans_eq (hr z).symm)
      (q := fun z => gap (r n) w z + gap (r m) w z) (fun z => ?_) x y).trans_eq ?_
    · rw [hr]; exact gap_step _ _ _
    · rw [comp_add_rate (hg n) hu hu]
  have he (x y : Space) (hn : x ≠ y) : Tendsto (fun n => e n x y) atTop (𝓝 0) := by
    have h0 : (0:ℝ≥0∞) = ∫⁻ z, U (x-z) * 0 * U (z-y) := by simp
    rw [h0]
    have hf := hS.two_steps h hn
    refine tendsto_lintegral_of_dominated_convergence
      (fun z => U (x-z) * (2 * s z) * U (z-y)) (fun n => link_measurable (hg n) hu hu x y)
      (fun n => ?_) ?_ ?_
    · filter_upwards [hws] with z hz
      refine mul_le_mul_left (mul_le_mul_right ?_ _) _
      rw [two_mul]
      exact add_le_add (tsub_le_self.trans (hrs n z)) (tsub_le_self.trans hz)
    · have hk : (∫⁻ z, U (x-z) * (2 * s z) * U (z-y)) = 2 * comp s (free U) (free U) x y := by
        rw [comp,← lintegral_const_mul _ (link_measurable hS.measurable hu hu x y)]
        exact lintegral_congr fun z => by rw [free,free]; ring
      rw [hk]
      exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top hf
    · filter_upwards [hl,ae_off x,ae_off y] with z hz hx hy
      have hwz : w z ≠ ∞ := ne_top_of_le_ne_top hw.finite (hw.le z)
      have h₁ : Tendsto (fun n => r n z - w z) atTop (𝓝 0) := by
        simpa only [tsub_self] using! ENNReal.Tendsto.sub hz (tendsto_const_nhds (x := w z)) (.inl hwz)
      have h₂ : Tendsto (fun n => w z - r n z) atTop (𝓝 0) := by
        simpa only [tsub_self] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := w z)) hz (.inl hwz)
      have h₃ := h₁.add h₂
      rw [add_zero] at h₃
      exact ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul h₃
        (.inr (h.finite _ (sub_ne_zero.mpr hx.symm)))) (.inr (h.finite _ (sub_ne_zero.mpr hy)))
  have hUfin {x y : Space} (hn : x ≠ y) := h.finite _ (sub_ne_zero.mpr hn)
  let L (x y : Space) : ℝ≥0∞ := limsup (fun n => A n x y) atTop
  have hLm : Measurable (Function.uncurry L) := Measurable.limsup fun n => (hA n).measurable
  have hLd (x : Space) : L x x = ∞ := by
    simp only [L,(hA _).diagonal,limsup_const]
  have hLU (x y : Space) : L x y ≤ U (x-y) :=
    limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n => (hA n).le x y)
  have ht (x y : Space) : Tendsto (fun n => A n x y) atTop (𝓝 (L x y)) := by
    rcases eq_or_ne x y with rfl|hn
    · simp only [hLd,(hA _).diagonal]; exact tendsto_const_nhds
    have h₁ (m : ℕ) : L x y ≤ A m x y + e m x y := by
      have hk : Tendsto (fun n => A m x y + (e n x y + e m x y)) atTop
          (𝓝 (A m x y + (0 + e m x y))) := tendsto_const_nhds.add ((he x y hn).add tendsto_const_nhds)
      rw [zero_add] at hk
      exact (limsup_le_limsup (Eventually.of_forall fun n => hc n m x y)).trans_eq hk.limsup_eq
    have h₂ (m : ℕ) : A m x y ≤ L x y + e m x y := by
      have hk : Tendsto (fun n => A m x y - (e m x y + e n x y)) atTop
          (𝓝 (A m x y - (e m x y + 0))) := ENNReal.Tendsto.sub tendsto_const_nhds
        (tendsto_const_nhds.add (he x y hn)) (.inl (ne_top_of_le_ne_top (hUfin hn) ((hA m).le x y)))
      rw [add_zero] at hk
      refine tsub_le_iff_right.mp (hk.limsup_eq.symm.trans_le ?_)
      exact limsup_le_limsup (Eventually.of_forall fun n => tsub_le_iff_right.mpr (hc m n x y))
    refine (ENNReal.tendsto_nhds (ne_top_of_le_ne_top (hUfin hn) (hLU x y))).mpr fun ε hε => ?_
    filter_upwards [(he x y hn).eventually_le_const hε] with m hm
    exact ⟨tsub_le_iff_right.mpr ((h₁ m).trans (add_le_add le_rfl hm)),
      (h₂ m).trans (add_le_add le_rfl hm)⟩
  refine ⟨L,hLm,hLd,fun x y => ?_,fun x y => ?_⟩
  · rcases eq_or_ne x y with rfl|hn
    · rw [hLd,top_add,sub_self,h.origin]
    refine tendsto_nhds_unique ((ht x y).add ?_)
      (tendsto_const_nhds.congr fun n => ((hA n).right x y).symm)
    refine tendsto_lintegral_of_dominated_convergence (fun z => U (x-z) * s z * U (z-y))
      (fun n => link_measurable (hs n).measurable (hA n).measurable hu x y)
      (fun n => ae_of_all _ fun z => mul_le_mul_left (mul_le_mul' ((hA n).le x z) (hrs n z)) _)
      (hS.two_steps h hn) ?_
    filter_upwards [hl,ae_off x,ae_off y] with z hz hx hy
    exact ENNReal.Tendsto.mul_const (ENNReal.Tendsto.mul (ht x z)
      (.inr (ne_top_of_le_ne_top hw.finite (hw.le z))) hz
      (.inr (ne_top_of_le_ne_top (hUfin hx.symm) (hLU x z)))) (.inr (hUfin hy))
  · rcases eq_or_ne x y with rfl|hn
    · rw [hLd,top_add,sub_self,h.origin]
    refine tendsto_nhds_unique ((ht x y).add ?_)
      (tendsto_const_nhds.congr fun n => ((hA n).left x y).symm)
    refine tendsto_lintegral_of_dominated_convergence (fun z => U (x-z) * s z * U (z-y))
      (fun n => link_measurable (hs n).measurable hu (hA n).measurable x y)
      (fun n => ae_of_all _ fun z => mul_le_mul' (mul_le_mul_right (hrs n z) _) ((hA n).le z y))
      (hS.two_steps h hn) ?_
    filter_upwards [hl,ae_off x,ae_off y] with z hz hx hy
    refine ENNReal.Tendsto.mul (ENNReal.Tendsto.const_mul hz (.inr (hUfin hx.symm)))
      (.inr (ne_top_of_le_ne_top (hUfin hy) (hLU z y))) (ht z y)
      (.inr (ENNReal.mul_ne_top (hUfin hx.symm) (ne_top_of_le_ne_top hw.finite (hw.le z))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
