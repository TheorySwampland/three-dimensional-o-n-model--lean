module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth

/-!
# Derivatives of the exterior vector

The Gram kernel of two exterior words is a magnetic word with one group
reflected. Its derivatives control all derivatives of the vector itself,
again with a fixed power of the inverse spacing.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {κ : Type} [Fintype κ] {δ R : ℝ}

/-- Distinct points outside the closed unit ball. -/
def Exterior (y : κ → Point 2) : Prop := Injective y ∧ ∀ i, 1 < radius (y i)

theorem exterior_open : IsOpen {y : κ → Point 2 | Exterior y} := by
  have h₁ : IsOpen {y : κ → Point 2 | Injective y} := by
    have hc : Continuous fun (y : κ → Point 2) (i : Fin (Fintype.card κ)) =>
      y ((Fintype.equivFin κ).symm i) := by fun_prop
    convert (Fixed.Construction.isOpen_injective_config (Fintype.card κ)).preimage hc using 1
    ext y
    exact (Equiv.injective_comp (Fintype.equivFin κ).symm y).symm
  have h₂ : IsOpen {y : κ → Point 2 | ∀ i, 1 < radius (y i)} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_radius.comp (continuous_apply i))
  exact h₁.inter h₂

/-- The conformal factor of the exterior word. -/
def weight (Δ : ℝ) (y : κ → Point 2) : ℝ :=
  ∏ i : Fin (Fintype.card κ), radius (inversion (y ((Fintype.equivFin κ).symm i))) ^ (2 * Δ)

theorem point_ne {p : Point 2} (hp : 1 < radius p) : p ≠ 0 := by
  rintro rfl
  simp [radius] at hp
  linarith

theorem weight_bound (hΔ : 0 ≤ Δ) {y : κ → Point 2} (hy : ∀ i, 1 < radius (y i)) :
    0 ≤ weight Δ y ∧ weight Δ y ≤ 1 := by
  refine ⟨Finset.prod_nonneg fun i _ => Real.rpow_nonneg (radius_nonneg _) _,
    Finset.prod_le_one₀ (fun i _ => Real.rpow_nonneg (radius_nonneg _) _) fun i _ => ?_⟩
  rw [inv_radius (point_ne (hy _))]
  exact Real.rpow_le_one (inv_nonneg.mpr (radius_nonneg _)) (inv_le_one_of_one_le₀ (hy _).le)
    (by positivity)

theorem inner_good {y : κ → Point 2} (hy : Exterior y) :
    Good fun i : Fin (Fintype.card κ) => inversion (y ((Fintype.equivFin κ).symm i)) := by
  refine ⟨inv_injective.comp (hy.1.comp (Equiv.injective _)),
    fun i => inv_ne (point_ne (hy.2 _)), fun i => ?_⟩
  rw [inv_radius (point_ne (hy.2 _))]
  exact inv_lt_one_of_one_lt₀ (hy.2 _)

theorem outer_smooth (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (l : κ → Fin 2) :
    ContDiffOn ℝ ∞ (outer K Δ l) {y : κ → Point 2 | Exterior y} := by
  intro y hy
  have hp (i : Fin (Fintype.card κ)) : ContDiffAt ℝ ∞
      (fun y : κ → Point 2 => inversion (y ((Fintype.equivFin κ).symm i))) y := by
    have he : ContDiffAt ℝ ∞ inversion (y ((Fintype.equivFin κ).symm i)) :=
      UniqueCFT.Kelvin.inv_smooth (point_ne (hy.2 _))
    exact he.comp y (contDiffAt_apply ℝ _ _ y)
  have hw : ContDiffAt ℝ ∞ (weight (κ := κ) Δ) y := by
    refine contDiffAt_prod fun i _ => ?_
    have hr := (radius_smooth (inv_ne (point_ne (hy.2 ((Fintype.equivFin κ).symm i))))).comp y (hp i)
    exact hr.rpow_const_of_ne (radius_pos (inv_ne (point_ne (hy.2 _)))).ne'
  have hs := (state_smooth hc (l ∘ (Fintype.equivFin κ).symm) (inner_good hy)).comp y
    (contDiffAt_pi.mpr hp)
  exact (hw.smul hs).contDiffWithinAt

theorem outer_gram (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (l : κ → Fin 2)
    {a b : κ → Point 2} (ha : Exterior a) (hb : Exterior b) :
    ⟪outer K Δ l a, outer K Δ l b⟫ = weight Δ a *
      word K (Sum.elim (l ∘ (Fintype.equivFin κ).symm) l)
        (Sum.elim (fun i => inversion (a ((Fintype.equivFin κ).symm i))) b) := by
  rw [← inner_outer hc _ (inner_good ha) l hb.1 hb.2, ← real_inner_smul_left]
  rfl

/-- Points at spacing δ in a fixed shell outside the unit ball. -/
structure Shell (δ R : ℝ) (y : κ → Point 2) : Prop where
  apart : Apart δ y
  lower : ∀ i, 3/2 ≤ radius (y i)
  upper : ∀ i, radius (y i) ≤ R

omit [Fintype κ] in
theorem Shell.exterior {y : κ → Point 2} (hy : Shell δ R y) (hδ : 0 < δ) : Exterior y :=
  ⟨hy.apart.injective hδ, fun i => by linarith [hy.lower i]⟩

theorem Shell.join {a b : κ → Point 2} (ha : Shell δ R a) (hb : Shell δ R b)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hR : 2 ≤ R) :
    Apart (δ / (2 * R^2)) (Sum.elim
      (fun i : Fin (Fintype.card κ) => inversion (a ((Fintype.equivFin κ).symm i))) b) := by
  have hq : (1:ℝ) ≤ R^2 := by nlinarith
  have hδ' : δ / (2 * R^2) ≤ δ / R^2 := by
    refine div_le_div_of_nonneg_left hδ.le (by positivity) ?_
    linarith
  have hδ₂ : δ / R^2 ≤ δ := div_le_self hδ.le hq
  have hδ₃ : δ / (2 * R^2) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hn (i) : a i ≠ 0 := point_ne (by linarith [ha.lower i])
  have hcross (i) (j) : δ / (2 * R^2) ≤ radius (b j - inversion (a i)) := by
    have h₂ := Fixed.Shell.Plane.radius_sub (b j) (inversion (a i))
    have h₃ : radius (inversion (a i)) ≤ 2/3 := by
      rw [inv_radius (hn i)]
      refine (inv_anti₀ (by norm_num) (ha.lower i)).trans_eq (by norm_num)
    linarith [hb.lower j]
  rintro (i | i) (j | j) hij
  · simp only [Sum.elim_inl]
    have hne : (Fintype.equivFin κ).symm i ≠ (Fintype.equivFin κ).symm j :=
      fun h => hij (congrArg Sum.inl ((Fintype.equivFin κ).symm.injective h))
    have hd : radius (inversion (a ((Fintype.equivFin κ).symm i)) -
        inversion (a ((Fintype.equivFin κ).symm j))) = _ :=
      UniqueCFT.radius_sub_inversion (hn _) (hn _)
    rw [hd]
    refine hδ'.trans (div_le_div₀ (radius_nonneg _) (ha.apart _ _ hne)
      (mul_pos (radius_pos (hn _)) (radius_pos (hn _))) ?_)
    rw [sq]
    exact mul_le_mul (ha.upper _) (ha.upper _) (radius_nonneg _) (by linarith)
  · rw [Sum.elim_inl, Sum.elim_inr, ← radius_neg, neg_sub]
    exact hcross _ _
  · exact hcross _ _
  · exact (hδ'.trans hδ₂).trans (hb.apart _ _ fun h => hij (congrArg Sum.inr h))

/-- The second exterior group moves holomorphically, point by point. -/
theorem gram_lines [DecidableEq κ] (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hR : 2 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ D : ℕ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ (l : κ → Fin 2) (a b : κ → Point 2),
      Shell δ R a → Shell δ R b → ∀ (j : κ) (d : Fin 3), ∃ F : ℂ → ℂ,
        DifferentiableOn ℂ F (ball 0 (δ/(2*R^2)/16)) ∧
        (∀ w ∈ ball 0 (δ/(2*R^2)/16), ‖F w‖ ≤ C * ((δ/(2*R^2))⁻¹) ^ D) ∧
        ∀ t : ℝ, |t| < δ/(2*R^2)/16 →
          F t = (⟪outer K Δ l a, outer K Δ l (update b j (b j + t • axis d))⟫ : ℂ) := by
  have hc := magneticExtension_conformal hν hS h
  obtain ⟨C, hC, hs⟩ := word_section (ι := Fin (Fintype.card κ) ⊕ κ) hν hS h
  refine ⟨C, hC, 2 * Fintype.card (Fin (Fintype.card κ) ⊕ κ) + 1,
    fun δ hδ h₁ l a b ha hb j d => ?_⟩
  have hq : (1:ℝ) ≤ 2 * R^2 := by nlinarith
  have hε : 0 < δ/(2*R^2) := by positivity
  have hε' : δ/(2*R^2) ≤ δ := div_le_self hδ.le hq
  have hj := ha.join hb hδ h₁ hR
  obtain ⟨F, hF, hb', ht⟩ := hs _ hε (hε'.trans h₁)
    (Sum.elim (l ∘ (Fintype.equivFin κ).symm) l) _ hj (Sum.inr j) _ (radius_axis d)
  have hw := weight_bound (by linarith [h.lower] : 0 ≤ Δ) (ha.exterior hδ).2
  refine ⟨fun w => (weight Δ a : ℂ) * F w, hF.const_mul _, fun w hw' => ?_, fun t ht' => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans (hb' w hw')
  · have hu : Exterior (update b j (b j + t • axis d)) := by
      refine ⟨(hb.apart.mono hε').move hε j (radius_axis d) ht', fun i => ?_⟩
      by_cases hi : i = j
      · subst i
        rw [update_self]
        have h₂ := radius_triangle (b j + t • axis d) (-(t • axis d))
        rw [add_neg_cancel_right, radius_neg, radius_line t (radius_axis d)] at h₂
        linarith [hb.lower j]
      · rw [update_of_ne hi]
        linarith [hb.lower i]
    change (weight Δ a : ℂ) * F t = _
    rw [ht t ht', outer_gram hc l (ha.exterior hδ) hu, Complex.ofReal_mul,
      Sum.update_elim_inr, Sum.elim_inr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
