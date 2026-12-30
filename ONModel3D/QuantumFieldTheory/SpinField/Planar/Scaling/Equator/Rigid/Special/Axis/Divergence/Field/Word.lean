module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Mixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Ordered.Product
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.ProductLimit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.PlaneWord.Geometry
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Tactic.Linarith

/-! Products of smeared fields with pairwise disjoint compact supports on one
side of the plane are total in the time-zero space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Interaction (Reconstructs)
open Probe (Letter Traces placed)
open Recovery.Plane (space future)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology ENNReal

/-- A vanishing pairing with square bounded products passes to their limit
in measure. -/
private theorem pairing_zero {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : ℕ → I → Ω → ℝ} {g : I → Ω → ℝ} {u : Ω → ℂ} (hu : MemLp u 2 μ)
    (hF : ∀ n i, AEStronglyMeasurable (F n i) μ)
    (h : ∀ i, TendstoInMeasure μ (fun n => F n i) atTop (g i)) (hG : MemLp (fun w => ∏ i, g i w) 2 μ) {R : ℝ}
    (hb : ∀ n, Integrable (fun w => (∏ i, F n i w)^2) μ ∧ (∫ w, (∏ i, F n i w)^2 ∂μ) ≤ R)
    (hz : ∀ᶠ n in atTop, (∫ w, u w * ((∏ i, F n i w : ℝ) : ℂ) ∂μ) = 0) :
    (∫ w, u w * ((∏ i, g i w : ℝ) : ℂ) ∂μ) = 0 := by
  obtain ⟨b,hb',hae⟩ := Margin.PlaneWord.extract h Finset.univ
  let P (n : ℕ) (w : Ω) : ℝ := ∏ i, F (b n) i w
  let f (n : ℕ) (w : Ω) : ℂ := u w * (P n w : ℂ)
  have hPm (n : ℕ) : AEStronglyMeasurable (P n) μ := by
    have he : P n = ∏ i, F (b n) i := funext fun w => (Finset.prod_apply w _ _).symm
    rw [he]
    exact Finset.aestronglyMeasurable_prod _ fun i _ => hF _ i
  have hP (n : ℕ) : MemLp (P n) 2 μ := by
    refine (memLp_two_iff_integrable_sq (hPm n)).mpr (hb (b n)).1
  have hPn (n : ℕ) : eLpNorm (P n) 2 μ ≤ ENNReal.ofReal (√R) := by
    rw [← ENNReal.ofReal_toReal (hP n).eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have h₁ := (hP n).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    rw [h₁,ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_ofNat,Real.norm_eq_abs,sq_abs]
    rw [← one_div,← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (hb (b n)).2
  have hfm (n : ℕ) : AEStronglyMeasurable (f n) μ :=
    hu.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable (hPm n))
  have hui : UnifIntegrable f 1 μ := by
    let c := ENNReal.ofReal (√R) + 1
    have hc₀ : c ≠ 0 := by simp [c]
    have hc₁ : c ≠ ⊤ := by simp [c]
    refine unifIntegrable_iff'.mpr fun ε hε => ?_
    obtain ⟨δ,hδ,h₁⟩ := unifIntegrable_iff'.mp (unifIntegrable_const (ι := Unit) (by norm_num)
      ENNReal.ofNat_ne_top hu) (ε/c) (ENNReal.div_pos hε.ne' hc₁)
    refine ⟨δ,hδ,fun n A hA hAδ => ?_⟩
    have hq : eLpNorm (fun w => (P n w : ℂ)) 2 (μ.restrict A) ≤ c := by
      have h₂ : eLpNorm (fun w => (P n w : ℂ)) 2 (μ.restrict A) = eLpNorm (P n) 2 (μ.restrict A) :=
        eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable (hPm n)).restrict
          (hPm n).restrict (.of_forall fun w => Complex.norm_real _)
      rw [h₂]
      exact ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hPn n)).trans (le_add_right le_rfl)
    have h₃ := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) (μ := μ.restrict A)
      (f := fun w => (P n w : ℂ)) (φ := u)
      hu.aestronglyMeasurable.restrict (Complex.continuous_ofReal.comp_aestronglyMeasurable (hPm n)).restrict
    refine h₃.trans ((mul_le_mul' (h₁ () A hA hAδ) hq).trans_eq ?_)
    exact ENNReal.div_mul_cancel hc₀ hc₁
  have hlim := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hfm
    (memLp_one_iff_integrable.mpr (hu.integrable_mul hG.ofReal)) hui (by
      filter_upwards [hae] with w hw
      exact ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_finsetProd _ fun i hi => hw i hi)).const_mul _)
  have hint := tendsto_integral_of_L1' _ (Eventually.of_forall fun n => hu.integrable_mul (hP n).ofReal) hlim
  refine (tendsto_nhds_unique (hint.congr' ?_) tendsto_const_nhds)
  filter_upwards [hb'.tendsto_atTop.eventually hz] with n hn
  exact hn

theorem disjoint_total {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {z : Spacing → Spacing} {Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (u : space Q)
    (hz : ∀ (m : ℕ) (l : Fin m → Fin 2) (f : Fin m → RealTest),
      (∀ i, HasCompactSupport ⇑(f i)) → (∀ i, tsupport ⇑(f i) ⊆ future) →
      (Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) →
      (∫ w, star (u.val w) * ((∏ i, w (componentTest (l i) (f i)) : ℝ) : ℂ) ∂Q.toMeasure) = 0) :
    u = 0 := by
  obtain ⟨M,J,hw⟩ := FirstZero.Heat.cluster_reconstructs hν hS hp hQ
  obtain ⟨T⟩ := Probe.traces hν hS hp hQ hw.1
  refine MagneticNet.trace_total hν hS ha hl hp hQ T u (fun k b s hs hi => ?_) hn
  obtain ⟨R,hR⟩ := Margin.PlaneWord.placed_square_bound hν hS ha hl hp hQ hw.1 (fun i => (b i).color) s
    (fun i => (b i).plane_smooth) (fun i => (b i).plane_compact) (fun i => (b i).plane_nonneg)
  refine pairing_zero (Lp.memLp u.val).star (fun n i => (continuous_eval_const _).aestronglyMeasurable)
    (fun i => Margin.PlaneWord.placed_inMeasure hν hS ha hl hw.1 (b i).color (s i)
      (T.limit (b i).color (b i).level (b i).point.2) (T.real (b i).color (b i).level (b i).point.2))
    (MagneticNet.product_memLp hν hS ha hl hp hQ hw.1 T b s) hR ?_
  have hsep := Margin.PlaneWord.placed_eventually_separate (fun i => (b i).plane_smooth)
    (fun i => (b i).plane_compact) hi
  have hfut (i) := Margin.PlaneWord.placed_time_support (fun i => (b i).plane_smooth)
    (fun i => (b i).plane_compact) (hs i) s i
  filter_upwards [hsep,eventually_all.mpr hfut] with n h₁ h₂
  refine hz k (fun i => (b i).color) _
    (fun i => Margin.PlaneWord.placed_compact (fun i => (b i).plane_smooth) (fun i => (b i).plane_compact) n s i)
    (fun i x hx => ?_) h₁
  have h₃ := (abs_lt.mp (h₂ i x hx)).1
  exact show 0 < x 0 by linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
