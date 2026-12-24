module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Mixture
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Focus

/-! A radially decreasing potential of a window is bounded everywhere by a fixed multiple of its bound on the window. Every direction class contains a nearest point of the support, which is closer to all other points of the class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold Metric
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open Bridge.Chain.Local (World Leg Mark Forked limitField magnet Setting Shell Round lawful)
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α t C δ ρ P : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {G ψ : Space → ℝ}


/-- Two vectors of one direction class are at most as far apart as the longer one is long. -/
theorem class_near {a b c : Space} (ha : ‖a-‖a‖ • c‖ ≤ 1/2*‖a‖) (hb : ‖b-‖b‖ • c‖ ≤ 1/2*‖b‖) (h : ‖a‖ ≤ ‖b‖) : ‖a-b‖ ≤ ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | h₀
  · rw [norm_zero] at h ⊢
    rw [norm_le_zero_iff.mp h,sub_zero,norm_zero]
  have hb₀ : 0 < ‖b‖ := norm_pos_iff.mpr h₀
  let s := ‖a‖/‖b‖
  have hs : 0 ≤ s := by positivity
  have hs' : s ≤ 1 := (div_le_one hb₀).mpr h
  have hsb : s*‖b‖ = ‖a‖ := div_mul_cancel₀ _ hb₀.ne'
  have e : a-b = (a-‖a‖ • c)-s • (b-‖b‖ • c)-(1-s) • b := by
    rw [smul_sub,smul_smul,hsb,sub_smul,one_smul]
    abel
  rw [e]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hs,Real.norm_of_nonneg (sub_nonneg.mpr hs')]
  have := mul_le_mul_of_nonneg_left hb hs
  linarith only [ha,this,hsb]

/-- Finitely many direction classes cover the space. -/
theorem exists_class : ∃ J : Finset Space, ∀ a : Space, ∃ c ∈ J, ‖a-‖a‖ • c‖ ≤ 1/2*‖a‖ := by
  obtain ⟨J,hJ,h⟩ := (isCompact_sphere (0:Space) 1).elim_nhds_subcover (fun c => ball c (1/2)) fun c _ => ball_mem_nhds c (by norm_num)
  refine ⟨insert 0 J,fun a => ?_⟩
  rcases eq_or_ne a 0 with rfl | h₀
  · exact ⟨0,Finset.mem_insert_self _ _,by simp⟩
  have ha : 0 < ‖a‖ := norm_pos_iff.mpr h₀
  have hs : ‖a‖⁻¹ • a ∈ sphere (0:Space) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ ha.ne']
  obtain ⟨c,hc,hc'⟩ := mem_iUnion₂.mp (h hs)
  refine ⟨c,Finset.mem_insert_of_mem hc,?_⟩
  rw [mem_ball,dist_eq_norm] at hc'
  have e : a-‖a‖ • c = ‖a‖ • (‖a‖⁻¹ • a-c) := by rw [smul_sub,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  rw [e,norm_smul,norm_norm,mul_comm]
  exact mul_le_mul_of_nonneg_right hc'.le ha.le

/-- The potential of a window is bounded by a fixed multiple of its bound on the window. -/
theorem pot_cap : ∃ N : ℝ, 0 < N ∧ ∀ (G ψ : Space → ℝ) (ρ P : ℝ), Regular G → (∀ x y, x ≠ 0 → ‖x‖ ≤ ‖y‖ → G y ≤ G x) → Window ψ ρ → 0 ≤ P →
    (∀ y, ψ y ≠ 0 → pot G ψ y ≤ P) → ∀ x, pot G ψ x ≤ N*P := by
  obtain ⟨J,hJ⟩ := exists_class
  refine ⟨J.card+1,by positivity,fun G ψ ρ P hG hanti hψ hP h x => ?_⟩
  have hc := hG.pot_continuous hψ.continuous (Order.Window.compact hψ)
  have hcl (y : Space) (hy : y ∈ tsupport ψ) : pot G ψ y ≤ P :=
    closure_minimal (fun y hy => h y hy) (isClosed_le hc continuous_const) hy
  let E (c : Space) : Set Space := tsupport ψ ∩ {z | ‖(z-x)-‖z-x‖ • c‖ ≤ 1/2*‖z-x‖}
  have hE (c : Space) : IsClosed (E c) := (isClosed_tsupport ψ).inter (isClosed_le (by fun_prop) (by fun_prop))
  have hK (c : Space) : IsCompact (E c) := (Order.Window.compact hψ).isCompact.of_isClosed_subset (hE c) inter_subset_left
  have hi := pot_integrable hG hψ
  -- one class is seen better from its nearest point
  have hone (c : Space) : ∫ z in E c, G (x-z)*ψ z ≤ P := by
    rcases (E c).eq_empty_or_nonempty with he | he
    · rw [he,Measure.restrict_empty,integral_zero_measure]
      exact hP
    obtain ⟨y,hy,hmin⟩ := (hK c).exists_isMinOn he (f := fun z => ‖z-x‖) (by fun_prop)
    refine le_trans ?_ (hcl y hy.1)
    have h₁ : ∫ z in E c, G (x-z)*ψ z ≤ ∫ z in E c, G (y-z)*ψ z := by
      refine setIntegral_mono_ae_restrict (hi x).integrableOn (hi y).integrableOn ?_
      have hx' : ∀ᵐ z : Space, z ≠ y := measure_eq_zero_iff_ae_notMem.mp (measure_singleton y)
      filter_upwards [ae_restrict_mem (hE c).measurableSet,ae_restrict_of_ae hx'] with z hz hzy
      refine mul_le_mul_of_nonneg_right (hanti _ _ (sub_ne_zero.mpr hzy.symm) ?_) (hψ.nonneg z)
      have h₂ := class_near hy.2 hz.2 (hmin hz)
      rw [sub_sub_sub_cancel_right] at h₂
      rwa [norm_sub_rev x z]
    refine h₁.trans (setIntegral_le_integral (hi y) (.of_forall fun z => mul_nonneg (hG.nonneg _) (hψ.nonneg z)))
  have hcover : ∀ z, G (x-z)*ψ z ≤ ∑ c ∈ J, (E c).indicator (fun z => G (x-z)*ψ z) z := fun z => by
    have hn (c : Space) : 0 ≤ (E c).indicator (fun z => G (x-z)*ψ z) z := indicator_nonneg (fun z _ => mul_nonneg (hG.nonneg _) (hψ.nonneg z)) z
    by_cases hz : ψ z = 0
    · rw [hz,mul_zero]
      exact Finset.sum_nonneg fun c _ => hn c
    obtain ⟨c,hc,hc'⟩ := hJ (z-x)
    have hm : z ∈ E c := ⟨subset_tsupport ψ hz,hc'⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun c => (E c).indicator (fun z => G (x-z)*ψ z) z) (fun c _ => hn c) hc)
    rw [indicator_of_mem hm]
  calc pot G ψ x ≤ ∫ z, ∑ c ∈ J, (E c).indicator (fun z => G (x-z)*ψ z) z :=
        integral_mono (hi x) (integrable_finsetSum _ fun c _ => (hi x).indicator (hE c).measurableSet) hcover
    _ = ∑ c ∈ J, ∫ z in E c, G (x-z)*ψ z := by
      rw [integral_finsetSum _ fun c _ => (hi x).indicator (hE c).measurableSet]
      exact Finset.sum_congr rfl fun c _ => integral_indicator (hE c).measurableSet
    _ ≤ ∑ _c ∈ J, P := Finset.sum_le_sum fun c _ => hone c
    _ = J.card*P := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := by linarith only [hP]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
