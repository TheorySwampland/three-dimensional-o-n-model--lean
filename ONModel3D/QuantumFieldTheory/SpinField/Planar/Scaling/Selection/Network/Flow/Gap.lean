module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Diameter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Volume.Similarity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The cost of a new label in the gap integral. Beyond the distance to an old
label its ball is almost covered by the old one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Volume MeasureTheory Set Metric
open QFTInfra.Foundation (Point radius)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {z : ι → Point 2} {s : ι → ℝ}
    {z' : κ → Point 2} {s' : κ → ℝ}

/-- A ball without a second ball of the same radius. -/
theorem shift_volume {x y : Space} {u δ : ℝ} (hu : 0 < u) (hδ : dist x y ≤ δ) :
    volume.real (ball x u \ ball y u) ≤ 3*unitVolume*δ*u^2 := by
  have hv := unitVolume_pos
  have hd : 0 ≤ δ := dist_nonneg.trans hδ
  by_cases h : u ≤ δ
  · calc
      _ ≤ volume.real (ball x u) := measureReal_mono sdiff_subset measure_ball_lt_top.ne
      _ = u^3 * unitVolume := ball_volume x hu
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ unitVolume*u^2),
          mul_nonneg (mul_nonneg hv.le hd) (sq_nonneg u)]
  have hr : 0 < u - δ := by linarith only [h]
  have hs : ball x (u-δ) ⊆ ball y u := ball_subset_ball' (by linarith only [hδ])
  calc
    _ ≤ volume.real (ball x u \ ball x (u-δ)) :=
      measureReal_mono (sdiff_subset_sdiff_right hs)
        ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    _ = u^3 * unitVolume - (u-δ)^3 * unitVolume := by
      rw [measureReal_sdiff (ball_subset_ball (by linarith only [hd])) measurableSet_ball,
        ball_volume x hu,ball_volume x hr]
    _ ≤ _ := by
      have : u^3 - (u-δ)^3 ≤ 3*δ*u^2 := by
        nlinarith only [mul_nonneg (mul_nonneg hd hd) hr.le,mul_nonneg (mul_nonneg hd hd) hd,
          mul_nonneg (mul_nonneg hd hd) hu.le]
      nlinarith only [mul_le_mul_of_nonneg_left this hv.le]

/-- The new labels only see the part of their balls which is not covered
by one old label. -/
theorem mass_append (i : ι) {δ u : ℝ} (hi : ∀ k, radius (z' k - z i) ≤ δ) (hs : s i ≤ δ)
    (hu : 0 < u) :
    mass (Sum.elim z z') (Sum.elim s s') u ≤ mass z s u +
      ∑ k, if s' k ≤ u then unitVolume * min (u^3) (3*δ*u^2) else 0 := by
  classical
  have hv := unitVolume_pos
  let C : Set Space := if s i ≤ u then ball (center (z i)) u else ∅
  let E (k : κ) : Set Space := if s' k ≤ u then ball (center (z' k)) u \ C else ∅
  have hE (k : κ) : volume.real (E k) ≤
      if s' k ≤ u then unitVolume * min (u^3) (3*δ*u^2) else 0 := by
    unfold E
    split_ifs with h
    · rw [mul_min_of_nonneg _ _ hv.le]
      refine le_min ?_ ?_
      · refine (measureReal_mono sdiff_subset measure_ball_lt_top.ne).trans_eq ?_
        rw [ball_volume _ hu,mul_comm]
      · by_cases hsu : s i ≤ u
        · have hC : C = ball (center (z i)) u := ite_eq_left hsu
          rw [hC]
          refine (shift_volume hu ((dist_center _ _).trans_le (hi k))).trans_eq ?_
          ring
        · have hd : u ≤ δ := (lt_of_not_ge hsu).le.trans hs
          calc
            _ ≤ volume.real (ball (center (z' k)) u) :=
              measureReal_mono sdiff_subset measure_ball_lt_top.ne
            _ = u^3 * unitVolume := ball_volume _ hu
            _ ≤ _ := by
              have h₁ : 0 ≤ unitVolume*u^2 := by positivity
              have h₂ := mul_le_mul_of_nonneg_left hd h₁
              have h₃ := mul_nonneg h₁ (hu.le.trans hd)
              nlinarith only [h₂,h₃]
    · exact (measureReal_empty).le
  have hsub : balls (Sum.elim z z') (Sum.elim s s') u ⊆ balls z s u ∪ ⋃ k, E k := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_iUnion.mp hx
    cases j with
    | inl j => exact Or.inl (mem_iUnion.mpr ⟨j,hj,hx⟩)
    | inr k =>
      by_cases hy : x ∈ C
      · refine Or.inl (mem_iUnion.mpr ⟨i,?_⟩)
        unfold C at hy
        split_ifs at hy with h
        · exact ⟨h,hy⟩
        · exact hy.elim
      · refine Or.inr (mem_iUnion.mpr ⟨k,?_⟩)
        have hj' : s' k ≤ u := hj
        change x ∈ if s' k ≤ u then _ else _
        rw [ite_eq_left hj']
        exact ⟨hx,hy⟩
  have hfin (k : κ) : volume (E k) ≠ ⊤ := by
    unfold E
    split_ifs
    · exact ((measure_mono sdiff_subset).trans_lt measure_ball_lt_top).ne
    · simp
  have hfin' : volume (⋃ k, E k) ≠ ⊤ :=
    ((measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun k _ =>
      (hfin k).lt_top)).ne
  calc
    _ ≤ volume.real (balls z s u ∪ ⋃ k, E k) := measureReal_mono hsub
      (measure_union_lt_top (mass_finite z s u) hfin'.lt_top).ne
    _ ≤ volume.real (balls z s u) + volume.real (⋃ k, E k) := measureReal_union_le _ _
    _ ≤ _ := add_le_add le_rfl ((measureReal_iUnion_fintype_le _).trans
      (Finset.sum_le_sum fun k _ => hE k))

/-- The integral of the cost of one new label. -/
theorem gain_integral {δ σ D : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hD : δ ≤ D) (hσδ : σ ≤ δ) :
    ∫ u in Ioc σ D, min (u^3) (3*δ*u^2) / u^4 ≤ Real.log (δ/σ) + 3 := by
  have hc : ContinuousOn (fun u : ℝ => min (u^3) (3*δ*u^2) / u^4) (Icc σ D) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
    exact pow_ne_zero 4 (hσ.trans_le hu.1).ne'
  have hi := (hc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  rw [← Ioc_union_Ioc_eq_Ioc hσδ hD,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right hD))
    (hi.mono_set (Ioc_subset_Ioc_left hσδ))]
  refine add_le_add ?_ ?_
  · have h₁ : ∫ u in Ioc σ δ, u⁻¹ = Real.log (δ/σ) := by
      rw [← intervalIntegral.integral_of_le hσδ,integral_inv_of_pos hσ hδ]
    rw [← h₁]
    refine setIntegral_mono_on (hi.mono_set (Ioc_subset_Ioc_right hD)) ?_ measurableSet_Ioc
      fun u hu => ?_
    · have hc' : ContinuousOn (fun u : ℝ => u⁻¹) (Icc σ δ) :=
        continuousOn_id.inv₀ fun u hu => (hσ.trans_le hu.1).ne'
      exact (hc'.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
    · have hu₀ := hσ.trans hu.1
      calc
        _ ≤ u^3/u^4 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = u⁻¹ := by field_simp
  · have h₁ : ∫ u in Ioc δ D, (3*δ) * u^(-2:ℝ) ≤ 3 := by
      rw [integral_const_mul]
      have h₂ : ∫ u in Ioc δ D, u^(-2:ℝ) ≤ ∫ u in Ioi δ, u^(-2:ℝ) :=
        setIntegral_mono_set (integrableOn_Ioi_rpow_of_lt (by norm_num) hδ)
          ((ae_restrict_mem measurableSet_Ioi).mono fun u hu =>
            Real.rpow_nonneg (hδ.trans hu).le _) (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      rw [integral_Ioi_rpow_of_lt (by norm_num) hδ] at h₂
      have h₃ : -δ^((-2:ℝ)+1)/((-2:ℝ)+1) = δ⁻¹ := by
        rw [show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one,neg_div_neg_eq,div_one]
      rw [h₃] at h₂
      calc
        _ ≤ 3*δ*δ⁻¹ := mul_le_mul_of_nonneg_left h₂ (by positivity)
        _ = 3 := by field_simp
    refine (setIntegral_mono_on (hi.mono_set (Ioc_subset_Ioc_left hσδ)) ?_ measurableSet_Ioc
      fun u hu => ?_).trans h₁
    · exact ((integrableOn_Ioi_rpow_of_lt (by norm_num) hδ).mono_set Ioc_subset_Ioi_self).const_mul _
    · have hu₀ := hδ.trans hu.1
      rw [Real.rpow_neg hu₀.le,Real.rpow_two]
      calc
        _ ≤ 3*δ*u^2/u^4 := div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = _ := by field_simp

theorem gain_integrable {δ σ D : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun u : ℝ => min (u^3) (3*δ*u^2) / u^4) (Ioc σ D) := by
  have hc : ContinuousOn (fun u : ℝ => min (u^3) (3*δ*u^2) / u^4) (Icc σ D) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
    exact pow_ne_zero 4 (hσ.trans_le hu.1).ne'
  exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- New labels at a bounded distance of an old one cost the logarithm of
the ratio of the distance to their size. -/
theorem omega_append (hz : ∀ i, 0 < s i) (i : ι) {δ σ D : ℝ}
    (hi : ∀ k, radius (z' k - z i) ≤ δ) (hs : s i ≤ δ) (hσ : 0 < σ) (hσ' : ∀ k, σ ≤ s' k)
    (hσδ : σ ≤ δ) (hD : δ ≤ D) :
    omega (Sum.elim z z') (Sum.elim s s') D ≤
      omega z s D + Fintype.card κ * (unitVolume * (Real.log (δ/σ) + 3)) := by
  classical
  have hv := unitVolume_pos
  have hδ := hσ.trans_le hσδ
  let g (u : ℝ) := min (u^3) (3*δ*u^2) / u^4
  let G (u : ℝ) : ℝ := (Ici σ).indicator (fun u => (Fintype.card κ * unitVolume) * g u) u
  have hsub : Ici σ ∩ Ioc 0 D = Icc σ D := by
    ext u
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hσ.trans_le h.1,h.2⟩⟩
  have hgi : IntegrableOn g (Icc σ D) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact gain_integrable hσ
  have hG : IntegrableOn G (Ioc 0 D) := by
    rw [IntegrableOn,integrable_indicator_iff measurableSet_Ici,IntegrableOn,
      Measure.restrict_restrict measurableSet_Ici,hsub]
    exact hgi.const_mul _
  have hnew : ∀ j, 0 < Sum.elim s s' j := Sum.rec hz fun k => hσ.trans_le (hσ' k)
  have hle : ∀ u ∈ Ioc 0 D, density (Sum.elim z z') (Sum.elim s s') u ≤ density z s u + G u := by
    intro u hu
    have hm := mass_append (z := z) (s := s) (z' := z') (s' := s') i hi hs hu.1
    have hsum : (∑ k, if s' k ≤ u then unitVolume * min (u^3) (3*δ*u^2) else 0) / u^4 ≤ G u := by
      by_cases h : σ ≤ u
      · have he : G u = (Fintype.card κ * unitVolume) * g u := indicator_of_mem h _
        rw [he]
        have h₁ : 0 ≤ unitVolume * min (u^3) (3*δ*u^2) :=
          mul_nonneg hv.le (le_min (pow_nonneg hu.1.le 3)
            (mul_nonneg (mul_nonneg zero_le_three hδ.le) (sq_nonneg u)))
        have h₂ : (∑ k : κ, if s' k ≤ u then unitVolume * min (u^3) (3*δ*u^2) else 0) ≤
            Fintype.card κ * (unitVolume * min (u^3) (3*δ*u^2)) := by
          refine (Finset.sum_le_sum fun k _ => (ite_le_sup _ _ _).trans_eq
            (sup_eq_left.mpr h₁)).trans_eq ?_
          rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        refine (div_le_div_of_nonneg_right h₂ (by positivity)).trans_eq ?_
        unfold g
        ring
      · have he : G u = 0 := indicator_of_notMem h _
        have h₂ : (∑ k : κ, if s' k ≤ u then unitVolume * min (u^3) (3*δ*u^2) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => h ((hσ' k).trans hk)
        rw [he,h₂,zero_div]
    calc
      _ ≤ (mass z s u + ∑ k, if s' k ≤ u then unitVolume * min (u^3) (3*δ*u^2) else 0) / u^4 :=
        div_le_div_of_nonneg_right hm (by positivity)
      _ = density z s u + (∑ k, if s' k ≤ u then unitVolume * min (u^3) (3*δ*u^2) else 0) / u^4 :=
        add_div _ _ _
      _ ≤ _ := add_le_add le_rfl hsum
  have hint := (Volume.integrable z s D hz).add hG
  refine (setIntegral_mono_on (Volume.integrable _ _ D hnew) hint measurableSet_Ioc hle).trans ?_
  change ∫ u in Ioc 0 D, density z s u + G u ≤ _
  rw [integral_add (Volume.integrable z s D hz) hG]
  refine add_le_add le_rfl ?_
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,hsub,
    integral_Icc_eq_integral_Ioc,integral_const_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gain_integral hδ hσ hD hσδ) hv.le)
    (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
