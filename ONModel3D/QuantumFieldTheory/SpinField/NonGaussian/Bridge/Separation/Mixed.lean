module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Diagonal

/-! Let the outer shell escape after fixing the inner site. In this
order the reverse contribution under the square root goes to zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Column

open Filter
open scoped Topology

variable {G : Site → ℝ} {k : Site → Site → ℝ} {r : Site → ℝ} {C : ℝ}

theorem tendsto_one (h : Column G k r C) : Tendsto r cofinite (𝓝 1) := by
  have ht : Tendsto (fun x => C * G x) cofinite (𝓝 0) := by simpa using h.zero.const_mul C
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ht.eventually (gt_mem_nhds he)] with x hx
  rw [Real.dist_eq]
  exact (h.close x).trans_lt hx

private theorem outer (h : Column G k r C) (x : Site) {d : ℝ}
    (hd : k 0 x * (1 + C * G x) < d) :
    ∀ᶠ y in cofinite, order (k 0 x * k x y * r y) (k 0 y * k y x * r x) +
      k 0 y * (1 - r y) ≤ d := by
  have hc := h.constant
  have hg := h.pos x
  have hs : Tendsto (fun y => G (y-x) / G y) cofinite (𝓝 1) := by
    simpa only [sub_eq_add_neg] using h.shift (-x)
  have hz : Tendsto (fun y => G (x-y)) cofinite (𝓝 0) :=
    h.zero.comp (show Function.Injective (fun y => x-y) from sub_right_injective).tendsto_cofinite
  have hm : Tendsto (fun y => G (x-y) / G x + C * G y) cofinite (𝓝 0) := by
    simpa using (hz.div_const (G x)).add (h.zero.const_mul C)
  have ht : Tendsto (fun y => order (k 0 x * (G (y-x) / G y + C * G x) * r y)
      (C * (G (x-y) / G x + C * G y) * r x) + C * |1 - r y|) cofinite
      (𝓝 (k 0 x * (1 + C * G x))) := by
    have hl := ((((hs.add_const (C * G x)).const_mul (k 0 x)).mul h.tendsto_one).sqrt.add
      (((hm.const_mul C).mul_const (r x)).sqrt)).pow 2
    have hn : 0 ≤ k 0 x * (1 + C * G x) := mul_nonneg (h.nonneg _ _) (by positivity)
    simpa only [order,mul_one,mul_zero,zero_mul,Real.sqrt_zero,add_zero,Real.sq_sqrt hn,
      sub_self,abs_zero] using hl.add (((tendsto_const_nhds (x := (1:ℝ))).sub
        h.tendsto_one).abs.const_mul C)
  filter_upwards [ht.eventually (gt_mem_nhds hd)] with y hy
  refine le_trans ?_ (le_of_lt hy)
  refine add_le_add (order_mono ?_ ?_) ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h.localize x y)
      (h.nonneg _ _)) (h.limit _).1
  · exact mul_le_mul_of_nonneg_right (mul_le_mul (h.row _) (h.localize y x)
      (h.nonneg _ _) hc.le) (h.limit _).1
  · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (h.nonneg 0 y)).trans
      (mul_le_mul_of_nonneg_right (h.row _) (abs_nonneg _))

theorem mixed (h : Column G k r C) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x in cofinite, ∀ᶠ y in cofinite, energy k r x y ≤ r 0 + ε - k 0 y := by
  have hc := h.constant
  have hz : Tendsto (fun x => 2*C^2 * G x) cofinite (𝓝 0) := by
    simpa using h.zero.const_mul (2*C^2)
  filter_upwards [hz.eventually (gt_mem_nhds he)] with x hx
  have ht : k 0 x * (1 + C * G x) < k 0 x * r x + ε := by
    have hb := (abs_le.mp (h.close x)).1
    have hg := h.pos x
    change 2*C^2 * G x < ε at hx
    linarith only [hx,mul_le_mul_of_nonneg_left hb (h.nonneg 0 x),
      mul_le_mul_of_nonneg_right (h.row x) (show 0 ≤ C * G x by positivity)]
  filter_upwards [h.outer x ht] with y hy
  unfold energy
  linarith only [hy]

theorem lower (h : Column G k r C) (S : Shells G)
    {p : Filter ℕ} [p.NeBot] (hp : p ≤ atTop) {d : ℝ}
    (hn : Positive (energy k r)) (ht : Tendsto (fun n => S.avg n (k 0)) p (𝓝 d)) :
    d ≤ r 0 := by
  obtain ⟨D,hD⟩ := h.diagonal S
  exact S.lower hp hn (energy_symm k r) hD h.mixed ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Column
end
