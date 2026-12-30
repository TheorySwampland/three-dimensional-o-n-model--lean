module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Order
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Cross
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith

/-! A closed convex cone with nonnegative pairings, which contains the images of all
products of two events in a square-integrable realization, is exactly the image
of the nonnegative functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
  (positive positive_smul positive_closed)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product (cut cut_ae)
open MeasureTheory Set
open scoped InnerProductSpace

variable {X Y Z H : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X}
  [IsFiniteMeasure μ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "L" => Lp ℂ 2 μ

omit [IsFiniteMeasure μ] in
private theorem sum_mem {K : Set L} (h₀ : (0 : L) ∈ K) (ha : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) {ι : Type*}
    (s : Finset ι) {f : ι → L} (hf : ∀ i, f i ∈ K) : ∑ i ∈ s, f i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact h₀
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ha _ (hf i) _ ih

/-- A closed convex cone that contains all indicators contains all nonnegative functions. -/
theorem positive_subset {K : Set L} (hc : IsClosed K) (h₀ : (0 : L) ∈ K) (ha : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, (c : ℂ) • x ∈ K) (h : ∀ s hs, cut μ s hs (one μ) ∈ K) :
    positive μ ⊆ K := by
  intro x hx
  by_contra hn
  have hcv : Convex ℝ K := fun y hy z hz a b h₁ h₂ _ => by
    have e (c : ℝ) (v : L) : c • v = (c : ℂ) • v := (Complex.coe_smul c v).symm
    rw [e, e]
    exact ha _ (hs a h₁ y hy) _ (hs b h₂ z hz)
  obtain ⟨f, u, hf, hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hcv hc hn
  have hu₀ : 0 < u := by simpa using hf 0 h₀
  have hneg (y : L) (hy : y ∈ K) : (f y).re ≤ 0 := by
    by_contra hp
    have hp := not_le.mp hp
    have h₁ := hf _ (hs (u / (f y).re) (div_pos hu₀ hp).le y hy)
    rw [map_smul, smul_eq_mul] at h₁
    change (((u / (f y).re : ℝ) : ℂ) * f y).re < u at h₁
    rw [Complex.re_ofReal_mul, div_mul_cancel₀ _ hp.ne'] at h₁
    exact lt_irrefl _ h₁
  obtain ⟨w, hw⟩ := (InnerProductSpace.toDual ℂ L).surjective f
  have hwf (y : L) : f y = ⟪w, y⟫_ℂ := by rw [← hw, InnerProductSpace.toDual_apply_apply]
  have hwi : Integrable (⇑w) μ := (Lp.memLp w).integrable one_le_two
  have hr : ∀ᵐ z ∂μ, 0 ≤ -(w z).re :=
    ae_nonneg_of_forall_setIntegral_nonneg hwi.re.neg fun s ms _ => by
      have h₁ := hneg _ (h s ms)
      rw [hwf, ← inner_conj_symm, Complex.conj_re, inner_cut] at h₁
      have h₂ : ∫ z in s, ⟪(one μ) z, w z⟫_ℂ ∂μ = ∫ z in s, w z ∂μ :=
        setIntegral_congr_ae ms ((one_ae (μ := μ)).mono fun z hz _ => by rw [hz, RCLike.inner_apply']; simp)
      rw [h₂] at h₁
      change 0 ≤ ∫ z in s, -RCLike.re (w z) ∂μ
      rw [integral_neg, integral_re hwi.integrableOn]
      exact neg_nonneg.mpr h₁
  have hi := L2.integrable_inner (𝕜 := ℂ) w x
  have h₃ : (⟪w, x⟫_ℂ).re ≤ 0 := by
    rw [L2.inner_def]
    refine (integral_re hi).symm.trans_le (integral_nonpos_of_ae ?_)
    filter_upwards [hr, hx] with z h₁ h₂
    change (⟪w z, x z⟫_ℂ).re ≤ 0
    rw [RCLike.inner_apply']
    change (star (w z) * x z).re ≤ 0
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, h₂.2, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonneg.mp h₁) h₂.1
  rw [← hwf] at h₃
  exact absurd hu (not_lt.mpr (h₃.trans hu₀.le))

/-- The realization of a cone by the nonnegative functions. -/
theorem cone_match {P : Set H} (hc : IsClosed P) (h₀ : (0 : H) ∈ P) (ha : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hs : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ P, (c : ℂ) • x ∈ P)
    (hp : ∀ x ∈ P, ∀ y ∈ P, 0 ≤ (⟪x, y⟫_ℂ).re ∧ (⟪x, y⟫_ℂ).im = 0) (V : L ≃ₗᵢ[ℂ] H)
    {a : X → Y} {b : X → Z} (hg : ‹MeasurableSpace X› ≤ .comap a ‹_› ⊔ .comap b ‹_›)
    (ma : Measurable a) (mb : Measurable b)
    (hr : ∀ E hE F hF, V (cut μ (a ⁻¹' E) (ma hE) (cut μ (b ⁻¹' F) (mb hF) (one μ))) ∈ P) (f : L) :
    V f ∈ P ↔ f ∈ positive μ := by
  let K : Set L := V ⁻¹' P
  have kc : IsClosed K := hc.preimage V.continuous
  have k₀ : (0 : L) ∈ K := by change V 0 ∈ P; rwa [map_zero]
  have ka : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := fun x hx y hy => by
    change V (x + y) ∈ P
    rw [map_add]
    exact ha _ hx _ hy
  have ks : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ K, (c : ℂ) • x ∈ K := fun c h x hx => by
    change V _ ∈ P
    rw [map_smul]
    exact hs c h _ hx
  have hgrid (W : Set X) (h : Grid a b W) : cut μ W (h.measurable ma mb) (one μ) ∈ K := by
    have hm := h.measurable ma mb
    obtain ⟨I, _, q, E, hq, hE, rfl⟩ := h
    have he : cut μ _ hm (one μ) = ∑ k, cut μ (a ⁻¹' E k) (ma (hE k)) (cut μ (b ⁻¹' (q ⁻¹' {k})) (mb (hq k)) (one μ)) := by
      apply Lp.ext
      have hsum := Lp.coeFn_finsetSum Finset.univ fun k =>
        cut μ (a ⁻¹' E k) (ma (hE k)) (cut μ (b ⁻¹' (q ⁻¹' {k})) (mb (hq k)) (one μ))
      filter_upwards [cut_ae μ _ hm (one μ), hsum,
        ae_all_iff.mpr fun k => cut_ae μ _ (ma (hE k)) (cut μ (b ⁻¹' (q ⁻¹' {k})) (mb (hq k)) (one μ)),
        ae_all_iff.mpr fun k => cut_ae μ _ (mb (hq k)) (one μ)] with z h₁ h₂ h₃ h₄
      rw [h₁, h₂, Finset.sum_apply, Finset.sum_eq_single (q (b z))]
      · rw [h₃]
        by_cases hz : a z ∈ E (q (b z))
        · rw [indicator_of_mem (show z ∈ a ⁻¹' E (q (b z)) from hz), h₄,
            indicator_of_mem (show z ∈ b ⁻¹' (q ⁻¹' {q (b z)}) from rfl),
            indicator_of_mem (show z ∈ {x | a x ∈ E (q (b x))} from hz)]
        · rw [indicator_of_notMem (show z ∉ a ⁻¹' E (q (b z)) from hz),
            indicator_of_notMem (show z ∉ {x | a x ∈ E (q (b x))} from hz)]
      · intro k _ hk
        rw [h₃]
        by_cases hz : a z ∈ E k
        · rw [indicator_of_mem (show z ∈ a ⁻¹' E k from hz), h₄,
            indicator_of_notMem (show z ∉ b ⁻¹' (q ⁻¹' {k}) from fun h => hk h.symm)]
        · rw [indicator_of_notMem (show z ∉ a ⁻¹' E k from hz)]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [he]
    exact sum_mem k₀ ka _ fun k => hr (E k) (hE k) (q ⁻¹' {k}) (hq k)
  have hall (s : Set X) (ms : MeasurableSet s) : cut μ s ms (one μ) ∈ K := by
    have hd := grid_dense hg ma mb s ms (one μ)
    let T : L → L := fun v => (((1/2 : ℝ) : ℂ)) • (v + one μ)
    have ht : Continuous T := Continuous.const_smul (continuous_id.add continuous_const) ((1/2 : ℝ) : ℂ)
    have hT (W : Set X) (mW : MeasurableSet W) : T (sign W mW (one μ)) = cut μ W mW (one μ) := by
      have h₁ : cut μ W mW (one μ) + cut μ Wᶜ mW.compl (one μ) = one μ :=
        DFunLike.congr_fun (cut_split (μ := μ) W mW).2.2.2 (one μ)
      change ((1/2 : ℝ) : ℂ) • (cut μ W mW (one μ) - cut μ Wᶜ mW.compl (one μ) + one μ) = _
      nth_rewrite 3 [← h₁]
      rw [show cut μ W mW (one μ) - cut μ Wᶜ mW.compl (one μ) + (cut μ W mW (one μ) + cut μ Wᶜ mW.compl (one μ)) =
        (2 : ℂ) • cut μ W mW (one μ) by rw [two_smul]; abel, smul_smul]
      norm_num
    rw [← hT s ms]
    refine closure_minimal ?_ (kc.preimage ht) hd
    rintro _ ⟨W, hW, rfl⟩
    change T _ ∈ K
    rw [hT]
    exact hgrid W hW
  refine ⟨fun h => positive_of_cut fun s ms => ?_, fun h => positive_subset kc k₀ ka ks hall h⟩
  rw [← V.inner_map_map]
  exact hp _ (hall s ms) _ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
