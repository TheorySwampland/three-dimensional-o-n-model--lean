module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Bisect

/-! A homothetic copy with volume more than half cannot fit in the
retained half. This supplies a uniform factor strictly below one in
the width estimate, independent of the chosen normal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {v : E} {b : ℝ} {f : E → ℝ}

structure Scale (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  val : ℝ
  pos : 0 < val
  small : val < 1
  mass : (1/2 : ℝ) < val ^ Module.finrank ℝ E

theorem scale_exists (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Nonempty (Scale E) := by
  have h : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t < 1 ∧ (1/2 : ℝ) < t ^ Module.finrank ℝ E := by
    have hc : Continuous (fun t : ℝ => t ^ Module.finrank ℝ E) := continuous_id.pow _
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds (hc.continuousAt.eventually
        (lt_mem_nhds (show (1/2 : ℝ) < 1 ^ Module.finrank ℝ E by norm_num)))] with t ht hp hq
    exact ⟨hp,ht,hq⟩
  obtain ⟨t,hp,ht,hq⟩ := h.exists
  exact ⟨⟨t,hp,ht,hq⟩⟩

theorem Body.oversize (hk : Body K) (r : Scale E) (c : E) :
    volume.real K / 2 < volume.real (AffineMap.homothety c r.val '' K) := by
  rw [measureReal_def,measureReal_def,Measure.addHaar_image_homothety,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_of_nonneg (pow_nonneg r.pos.le _)]
  change volume.real K / 2 < _ * volume.real K
  linarith [mul_lt_mul_of_pos_right r.mass hk.positive]

theorem Median.width (hm : Median K v b) (hk : Body K) (r : Scale E) :
    ∃ x ∈ K, ∀ p ∈ cut K v b, ∀ q ∈ cut K v b,
      ⟪v,p⟫_ℝ ≤ (1-r.val) * ⟪v,q⟫_ℝ + r.val * ⟪v,x⟫_ℝ := by
  obtain ⟨c,hc,hmin⟩ := hk.compact.exists_isMinOn hk.nonempty (innerSL ℝ v).continuous.continuousOn
  have hn : ¬AffineMap.homothety c r.val '' K ⊆ cut K v b := by
    intro hsub
    exact (hk.oversize r c).not_ge ((measureReal_mono hsub
      (compact_cut hk.compact _ _).measure_lt_top.ne).trans_eq hm)
  obtain ⟨_,⟨x,hx,rfl⟩,hout⟩ := Set.not_subset.mp hn
  have he : AffineMap.homothety c r.val x = (1-r.val) • c + r.val • x := by
    rw [AffineMap.homothety_apply,vsub_eq_sub,vadd_eq_add,smul_sub,sub_smul,one_smul]
    abel
  have hh : (1-r.val) • c + r.val • x ∈ K :=
    hk.convex hc hx (sub_nonneg.mpr r.small.le) r.pos.le (sub_add_cancel _ _)
  rw [he] at hout
  have hb : b < ⟪v,(1-r.val) • c + r.val • x⟫_ℝ :=
    not_le.mp (fun h => hout ⟨hh,h⟩)
  rw [inner_add_right,inner_smul_right,inner_smul_right] at hb
  refine ⟨x,hx,?_⟩
  intro p hp q hq
  have hle : ⟪v,c⟫_ℝ ≤ ⟪v,q⟫_ℝ := hmin hq.1
  exact le_trans hp.2 (hb.le.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr r.small.le)) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
