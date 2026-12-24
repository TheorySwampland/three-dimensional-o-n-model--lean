module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Patch
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Phase
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Gap
import Mathlib.Tactic

/-! A finite square of radius `D` in a lattice plane predicts readings on one side
of the plane as well as the whole plane, up to a squared error of order
`1/D`, continuity/scalar-variance/aperture.md, (1). Every number of components
is allowed, and the readings may be arbitrary functions of one or two spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open MeasureTheory CenterPlane
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction (Side face)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem exists_unit_orthogonal (hN : 2 ≤ N.val) (e : Spin N) :
    ∃ u : SpinSpace N, ‖u‖ = 1 ∧ ⟪u,e.val⟫_ℝ = 0 := by
  have h₁ : ((ℝ ∙ e.val)ᗮ : Submodule ℝ (SpinSpace N)) ≠ ⊥ := by
    intro h
    have h₂ := (ℝ ∙ e.val).finrank_add_finrank_orthogonal
    rw [h,finrank_bot,finrank_euclideanSpace_fin] at h₂
    have h₃ := finrank_span_singleton (K := ℝ) (v := e.val)
      (norm_ne_zero_iff.mp (by rw [norm_eq_of_mem_sphere]; exact one_ne_zero))
    omega
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h₁
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  · rw [real_inner_smul_left,real_inner_comm,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv,mul_zero]

private theorem abs_pair_le {F G : C(SpinConfiguration N,ℝ)} (hF : ‖F‖ ≤ 1) (hG : ‖G‖ ≤ 1)
    (S : Set Site) : |(∫ σ, F σ * G σ ∂ν.toMeasure) - overlap ν S F G| ≤ 2 := by
  have h₁ {f : SpinConfiguration N → ℝ} (hf : ∀ᵐ σ ∂ν.toMeasure, ‖f σ‖ ≤ 1) :
      |∫ σ, f σ ∂ν.toMeasure| ≤ 1 := by
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hf
  have h₂ := h₁ (f := fun σ => F σ * G σ) (.of_forall fun σ => by
    rw [norm_mul]
    exact (mul_le_mul ((F.norm_coe_le_norm σ).trans hF) ((G.norm_coe_le_norm σ).trans hG)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have h₃ := h₁ (f := fun σ => given ν S F σ * given ν S G σ) (by
    filter_upwards [abs_condExp_le (μ := ν) S F,abs_condExp_le (μ := ν) S G] with σ hf hg
    rw [norm_mul]
    exact (mul_le_mul (hf.trans hF) (hg.trans hG) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  refine (abs_sub _ _).trans ?_
  change |∫ σ, F σ * G σ ∂ν.toMeasure| +
    |∫ σ, given ν S F σ * given ν S G σ ∂ν.toMeasure| ≤ 2
  linarith

/-- The error for one pair of readings on opposite sides. -/
theorem exists_pair_error (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 3) (o : Site) (D : ℕ) (A B : Finset Site)
      (F G : C(SpinConfiguration N,ℝ)), A.card ≤ 2 → B.card ≤ 2 →
      (∀ x ∈ A, x - o ∈ box (D/3) ∧ x i + 1 ≤ o i) →
      (∀ x ∈ B, x - o ∈ box (D/3) ∧ o i + 1 ≤ x i) →
      DependsOn (⇑F) (A : Set Site) → DependsOn (⇑G) (B : Set Site) → ‖F‖ ≤ 1 → ‖G‖ ≤ 1 →
        |(∫ σ, F σ * G σ ∂ν.toMeasure) - overlap ν (patch i o D : Set Site) F G| ≤
          C / (1 + D) := by
  obtain ⟨e,he⟩ := exists_direction hν
  obtain ⟨u,hu,hue⟩ := exists_unit_orthogonal hN e
  obtain ⟨c,hc,hd⟩ := exists_overlap_pair_le hβ hν (u := u)
    (by rw [he,real_inner_smul_right,hue,mul_zero])
  have hp : 0 ≤ price β 2 := by unfold price; positivity
  refine ⟨price β 2 * (12 * (12 * (6 * (2 * c)))) + 6,by positivity,
    fun i o D A B F G hA hB hAo hBo hF hG hF1 hG1 => ?_⟩
  have hD0 : (0:ℝ) < 1 + D := by positivity
  by_cases hD : 3 ≤ D
  · have hs := phase_screen (T := face o D) hN hβ hν he
      (closed_patch (r := D/3) (by omega) hAo hBo) hu hue hA hB hF hG
    refine hs.trans ?_
    have hrim {A' : Finset Site} (hA' : A'.card ≤ 2) :
        ((rim (patch i o D) A B A').card : ℝ) ≤ 12 := by
      have h₁ : (rim (patch i o D) A B A').card ≤ A'.card * 6 :=
        (Finset.card_le_card Finset.sdiff_subset).trans
          (Finset.card_biUnion_le_card_mul _ _ _ fun x _ => Directional.card_adjacent x)
      have h₂ : (rim (patch i o D) A B A').card ≤ 12 := by omega
      exact_mod_cast h₂
    have hterm {x y : Site} (hx : x ∈ rim (patch i o D) A B A) (hy : y ∈ rim (patch i o D) A B B)
        (k : Side) : |overlap ν (face o D k : Set Site) (component u x) (component u y)| ≤
          2 * c / (1 + D) := by
      have hx' := (mem_rim_near (fun x hx => (hAo x hx).1) hx).1
      have hy' := (mem_rim_near (fun x hx => (hBo x hx).1) hy).1
      refine (hd k.1 _ _ (face_subset o D k) x y (D/2) (by positivity)
        (face_distance hx' (by omega) k) (face_distance hy' (by omega) k)).trans ?_
      rw [div_le_div_iff₀ (by positivity) hD0]
      nlinarith [hc.le]
    have hsum : ∑ x ∈ rim (patch i o D) A B A, ∑ y ∈ rim (patch i o D) A B B, ∑ k,
        |overlap ν (face o D k : Set Site) (component u x) (component u y)| ≤
          12 * (12 * (6 * (2 * c / (1 + D)))) := by
      have hq : 0 ≤ 2 * c / (1 + D) := by positivity
      have h₁ {x y : Site} (hx : x ∈ rim (patch i o D) A B A)
          (hy : y ∈ rim (patch i o D) A B B) : ∑ k,
          |overlap ν (face o D k : Set Site) (component u x) (component u y)| ≤
            6 * (2 * c / (1 + D)) := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => hterm hx hy k).trans_eq ?_
        rw [nsmul_eq_mul,Finset.card_univ,show Fintype.card Side = 6 by decide]
        norm_num
      have h₂ {x : Site} (hx : x ∈ rim (patch i o D) A B A) : ∑ y ∈ rim (patch i o D) A B B, ∑ k,
          |overlap ν (face o D k : Set Site) (component u x) (component u y)| ≤
            12 * (6 * (2 * c / (1 + D))) := by
        refine (Finset.sum_le_card_nsmul _ _ _ fun y hy => h₁ hx hy).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hrim hB) (mul_nonneg (by norm_num) hq)
      refine (Finset.sum_le_card_nsmul _ _ _ fun x hx => h₂ hx).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hrim hA)
        (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hq))
    have hn : ‖F‖ * ‖G‖ * price β 2 ≤ price β 2 :=
      mul_le_of_le_one_left hp
        ((mul_le_mul hF1 hG1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    refine (mul_le_mul hn hsum (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      Finset.sum_nonneg fun k _ => abs_nonneg _) hp).trans ?_
    have h₁ : price β 2 * (12 * (12 * (6 * (2 * c / (1 + D))))) =
        price β 2 * (12 * (12 * (6 * (2 * c)))) / (1 + D) := by ring
    rw [h₁]
    exact div_le_div_of_nonneg_right (by linarith) hD0.le
  · refine (abs_pair_le hF1 hG1 _).trans ?_
    have h₁ : (D:ℝ) ≤ 2 := by exact_mod_cast (by omega : D ≤ 2)
    rw [le_div_iff₀ hD0]
    have h₂ : 0 ≤ price β 2 * (12 * (12 * (6 * (2 * c)))) := by positivity
    linarith

/-- Readings of one closed side at distance at least one from the plane. -/
def OnSide (i : Fin 3) (o : Site) (r : ℕ) (A : Finset Site) : Prop :=
  ∀ x ∈ A, x - o ∈ box r ∧ x i + 1 ≤ o i

/-- The finite square of radius `D` replaces the whole plane up to order `1/D`. -/
theorem aperture (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : IsPhase β ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin 3) (o : Site) (D : ℕ) {ι : Type} [Fintype ι] (b : ι → ℝ)
      (F : ι → C(SpinConfiguration N,ℝ)) (A : ι → Finset Site), (∀ a, ‖F a‖ ≤ 1) →
      (∀ a, (A a).card ≤ 2) → (∀ a, DependsOn (⇑(F a)) (A a : Set Site)) →
      (∀ a, OnSide i o (D/3) (A a)) →
        (∫ σ, (given ν (level i (o i)) (⇑(∑ a, b a • F a)) σ -
          given ν (patch i o D : Set Site) (⇑(∑ a, b a • F a)) σ) ^ 2 ∂ν.toMeasure) ≤
            C / (1 + D) * (∑ a, |b a|) ^ 2 := by
  obtain ⟨C,hC,h⟩ := exists_pair_error hN hβ hν
  refine ⟨C,hC,fun i o D ι _ b F A hF hA hd ho => ?_⟩
  refine gap_le hβ hν (patch_subset i o D) b F (fun a => (hd a).mono fun x hx => ?_) fun a a' => ?_
  · have h₁ := (ho a x hx).2
    change x i ≤ o i
    omega
  have hinv (x : Site) : mirror i (o i) (mirror i (o i) x) = x := by
    have h₁ := (mirror i (o i)).symm_apply_apply x
    rwa [mirror_symm] at h₁
  have himage : DependsOn (⇑(image i (o i) (F a)))
      ((A a).image (mirror i (o i)) : Set Site) := fun σ τ he => hd a fun x hx =>
    he (mirror i (o i) x) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  have hn : ‖image i (o i) (F a)‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).mpr fun σ =>
    ((F a).norm_coe_le_norm _).trans (hF a)
  have hs := h i o D (A a') ((A a).image (mirror i (o i))) (F a') (image i (o i) (F a)) (hA a')
    (Finset.card_image_le.trans (hA a)) (ho a') (fun x hx => ?_) (hd a') himage (hF a') hn
  · rw [overlap_comm]
    simpa only [mul_comm] using hs
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hzb,hzi⟩ := ho a z hz
    refine ⟨?_,by rw [mirror_apply]; omega⟩
    rw [PhaseDiagram.Pressure.box_mem_iff] at hzb ⊢
    intro j
    have h₁ := hzb j
    rw [Pi.sub_apply] at h₁ ⊢
    by_cases hj : j = i
    · subst hj
      rw [mirror_apply]
      omega
    · have h₂ : mirror i (o i) z j = z j := Function.update_of_ne hj _ _
      rw [h₂]
      exact h₁

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
