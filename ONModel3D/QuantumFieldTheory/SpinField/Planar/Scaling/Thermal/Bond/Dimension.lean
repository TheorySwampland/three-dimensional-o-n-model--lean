module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Line
import UniqueCFT.Analysis.Multiplicative

/-! Dilation homogeneity on the scalar line and nestedness on the
lattice imply the power law. The multiplicative character is measurable
by antitonicity of the actual projection norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {L : Line Q} {a b e : ℝ}

def Line.multiplier (L : Line Q) (b : ℝ) : ℝ :=
  if 1 ≤ b then ⟪L.sphere 1, L.sphere b⟫_ℝ else (⟪L.sphere 1, L.sphere b⁻¹⟫_ℝ)⁻¹

theorem Line.multiplier_pos (L : Line Q) (hb : 0 < b) : 0 < L.multiplier b := by
  unfold multiplier
  split
  · exact L.positive ‹_›
  · exact inv_pos.mpr (L.positive (one_le_inv₀ hb |>.mpr (not_le.mp ‹_›).le))

theorem Line.Dimension.multiplier_eq (hd : L.Dimension e) (hb : 0 < b) :
    L.multiplier b = b ^ (-e) := by
  unfold multiplier
  split
  · exact hd b ‹_›
  · rw [hd _ ((one_le_inv₀ hb).mpr (not_le.mp ‹_›).le), Real.inv_rpow hb.le, inv_inv]

theorem Line.Dimension.unique {d : ℝ} (hd : L.Dimension d) (he : L.Dimension e) : d = e := by
  have hh := (hd 2 one_le_two).symm.trans (he 2 one_le_two)
  exact neg_injective ((Real.strictMono_rpow_of_base_gt_one one_lt_two).injective hh)

theorem Line.Dimension.nonneg (hd : L.Dimension e) : 0 ≤ e := by
  have h := abs_real_inner_le_norm (L.sphere 1) (L.sphere 2)
  rw [hd 2 one_le_two, abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _), L.unit zero_lt_one,
    L.unit zero_lt_two, one_mul, ← Real.rpow_zero (2 : ℝ)] at h
  exact neg_nonpos.mp ((Real.strictMono_rpow_of_base_gt_one one_lt_two).le_iff_le.mp h)

variable (h : Realizes ν hS f hup L) (hν : IsFreeBoundaryState betaChi ν)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q))
include h hν hc

theorem Realizes.nested (ha : 0 < a) (hb : 1 ≤ b) :
    Tendsto (fun i => D ν (width (b*a) (u i)) / D ν (width a (u i))) atTop
      (𝓝 ⟪L.sphere 1, L.sphere b⟫_ℝ) := by
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨c,hc₁,hc₂⟩ := h a ha
  obtain ⟨d,hd₁,hd₂⟩ := h (b*a) (mul_pos hb' ha)
  have ht := (hc₂.inner hc hd₂).abs
  have he := L.homogeneous zero_lt_one hb' ha
  rw [one_mul] at he
  rw [he, abs_of_pos (L.positive hb)] at ht
  refine ht.congr fun i => ?_
  have hw : width a (u i) ≤ width (b*a) (u i) := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha.le hb) (Nat.cast_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 4)
  rw [real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul, hc₁, hd₁,
    one_mul, one_mul, near, near, direction_nested hν hw,
    abs_of_pos (div_pos (D_pos hν _) (D_pos hν _))]

theorem Realizes.multiplier (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun i => D ν (width (b*a) (u i)) / D ν (width a (u i)))
      atTop (𝓝 (L.multiplier b)) := by
  unfold Line.multiplier
  split
  · exact h.nested hν hc ha ‹_›
  · have hi := (one_le_inv₀ hb).mpr (not_le.mp ‹_›).le
    have ht := (h.nested hν hc (mul_pos hb ha) hi).inv₀ (L.positive hi).ne'
    simpa only [inv_mul_cancel_left₀ hb.ne', inv_div] using ht

theorem Realizes.multiplicative (ha : 0 < a) (hb : 0 < b) :
    L.multiplier (a*b) = L.multiplier a * L.multiplier b := by
  refine tendsto_nhds_unique_of_eventuallyEq (h.multiplier hν hc zero_lt_one (mul_pos ha hb))
    ((h.multiplier hν hc hb ha).mul (h.multiplier hν hc zero_lt_one hb)) ?_
  filter_upwards with i
  rw [mul_one, mul_one, div_mul_div_cancel₀ (D_pos hν _).ne']

theorem Realizes.dimension : ∃ e, L.Dimension e := by
  let F (t : ℝ) := L.multiplier (Real.exp t)
  have hm : Antitone F := by
    intro s t hst
    refine le_of_tendsto_of_tendsto' (h.multiplier hν hc zero_lt_one (Real.exp_pos t))
      (h.multiplier hν hc zero_lt_one (Real.exp_pos s)) fun i => ?_
    refine div_le_div_of_nonneg_right (D_antitone hν ?_) (D_pos hν _).le
    simp only [width, mul_one]
    gcongr
  obtain ⟨d,hd⟩ := UniqueCFT.exists_exp_of_measurable_mul F hm.measurable
    (fun t => L.multiplier_pos (Real.exp_pos t)) (fun s t => by
      unfold F
      rw [Real.exp_add, h.multiplicative hν hc (Real.exp_pos s) (Real.exp_pos t)])
  refine ⟨-d, fun b hb => ?_⟩
  have hb' := zero_lt_one.trans_le hb
  simpa only [F, Real.exp_log hb', Line.multiplier, ite_eq_left hb, neg_neg,
    Real.rpow_def_of_pos hb'] using hd (Real.log b)

/-- True one-end norm ratio at an arbitrary positive real multiple. -/
theorem Realizes.scale_D (hd : L.Dimension e) (ha : 0 < a) :
    Tendsto (fun i => D ν (a * u i) / D ν (u i)) atTop (𝓝 (a ^ (-e))) := by
  have ht := h.multiplier hν hc (show (0 : ℝ) < 4 by norm_num) ha
  rw [hd.multiplier_eq ha] at ht
  refine ht.congr fun _ => ?_
  unfold width
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
