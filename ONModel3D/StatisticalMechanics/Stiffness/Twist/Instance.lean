module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Link
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Tame

/-! The mean products of two oriented currents form a reflection positive
kernel. The two generators belong to the label, so one statement covers equal
and different generators. Every entry then has the critical decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState IsLocalL2)

variable {N : ℕ+} {β M : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {A : Bool → SpinSpace N →L[ℝ] SpinSpace N}

/-- One of two generators and an oriented axis. -/
abbrev Label : Type := Bool × Step

/-- The reflection of a label keeps the generator. -/
def mirror (v : Dir) (l : Label) : Label := (l.1, turn v l.2)

/-- The mean product of two oriented currents at displacement `z`. -/
def corr (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : Bool → SpinSpace N →L[ℝ] SpinSpace N) (l m : Label) (z : Site) : ℝ :=
  ∫ σ, link β (A l.1) l.2 0 σ * link β (A m.1) m.2 z σ ∂ν.toMeasure

theorem integral_link_mul (ht : IsTranslationInvariant ν) (l m : Label) (x y : Site) :
    (∫ σ, link β (A l.1) l.2 x σ * link β (A m.1) m.2 y σ ∂ν.toMeasure) =
      corr β ν A l m (y - x) := by
  rw [corr, ← Ward.integral_shift ht x
    (F := fun σ => link β (A l.1) l.2 0 σ * link β (A m.1) m.2 (y - x) σ)
    ((continuous_link _ _ _ _).mul (continuous_link _ _ _ _))]
  simp only [link_shift, add_zero, add_sub_cancel]

theorem corr_symm (ht : IsTranslationInvariant ν) (l m : Label) (z : Site) :
    corr β ν A l m z = corr β ν A m l (-z) := by
  rw [← zero_sub z, ← integral_link_mul ht, corr]
  simp only [mul_comm]

theorem IsMirrored.corr_mirror (hr : IsMirrored ν) (v : Dir) (l m : Label)
    (z : Site) : corr β ν A (mirror v l) (mirror v m) (reflect v 0 z) = corr β ν A l m z := by
  have hc := hr.linear v
  have hF : Continuous fun σ : SpinConfiguration N =>
      link β (A l.1) l.2 0 σ * link β (A m.1) m.2 z σ :=
    (continuous_link _ _ _ _).mul (continuous_link _ _ _ _)
  have h := integral_map hc.measurable.aemeasurable hF.aestronglyMeasurable (μ := ν.toMeasure)
  rw [hc.map_eq] at h
  rw [corr, corr, h]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [mirror, ← link_reflect, reflect_zero]

theorem corr_mirror (hr : IsReflectionPositiveState ν.toMeasure) (v : Dir) (l m : Label)
    (z : Site) : corr β ν A (mirror v l) (mirror v m) (reflect v 0 z) = corr β ν A l m z :=
  (isMirrored hr).corr_mirror v l m z

/-- Reflection positivity for finite sums of oriented currents. -/
theorem IsMirrored.corr_positive (hr : IsMirrored ν) (v : Dir) (k : ℤ)
    {ι : Type} [Fintype ι] (c : ι → ℝ) (l : ι → Label) (x : ι → Site)
    (hx : ∀ i, k + 2 ≤ level v (x i)) :
    0 ≤ ∑ i, ∑ j, c i * c j * corr β ν A (mirror v (l i)) (l j) (x j - reflect v k (x i)) := by
  let P (i : ι) (σ : SpinConfiguration N) := link β (A (l i).1) (l i).2 (x i) σ
  have hP (i) : Continuous (P i) := continuous_link _ _ _ _
  let F (σ : SpinConfiguration N) := ∑ i, c i * P i σ
  have hF : Continuous F := continuous_finsetSum _ fun i _ => continuous_const.mul (hP i)
  have hm : Continuous fun σ : SpinConfiguration N => σ ∘ reflect v k :=
    continuous_pi fun z => continuous_apply (reflect v k z)
  have hp := hr.positive v k
    (⋃ i, {x i, x i + shift (l i).2}) (Set.finite_iUnion fun i => by simp)
    (Set.iUnion_subset fun i => by
      rintro y (rfl | rfl)
      · have := hx i
        simp only [Set.mem_ofPred_eq]
        omega
      · have h1 := hx i
        have h2 := (_root_.abs_le.mp (abs_level_shift v (l i).2)).1
        simp only [Set.mem_ofPred_eq, level_add]
        omega) F
    ⟨hF.measurable, hF.memLp_of_hasCompactSupport (.of_compactSpace _), fun σ τ he =>
      Finset.sum_congr rfl fun i _ => by
        have h1 : σ (x i) = τ (x i) := he _ (Set.mem_iUnion.mpr ⟨i, by simp⟩)
        have h2 : σ (x i + shift (l i).2) = τ (x i + shift (l i).2) :=
          he _ (Set.mem_iUnion.mpr ⟨i, by simp⟩)
        simp only [P, link, h1, h2]⟩
  have hs (i j : ι) : (∫ σ, P j σ * P i (σ ∘ reflect v k) ∂ν.toMeasure) =
      corr β ν A (mirror v (l i)) (l j) (x j - reflect v k (x i)) := by
    rw [← integral_link_mul hr.stationary]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [P, mirror, link_reflect]
    exact mul_comm _ _
  have he : (∫ σ, F σ * F (σ ∘ reflect v k) ∂ν.toMeasure) =
      ∑ i, ∑ j, c i * c j * corr β ν A (mirror v (l i)) (l j) (x j - reflect v k (x i)) := by
    have hq (σ : SpinConfiguration N) : F σ * F (σ ∘ reflect v k) =
        ∑ i, ∑ j, c i * c j * (P j σ * P i (σ ∘ reflect v k)) := by
      simp only [F, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hi (i j : ι) : Integrable (fun σ => c i * c j * (P j σ * P i (σ ∘ reflect v k)))
        ν.toMeasure := (integrable ((hP j).mul ((hP i).comp hm))).const_mul _
    simp only [hq]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul, hs]
  rwa [he] at hp

theorem corr_positive (hr : IsReflectionPositiveState ν.toMeasure) (v : Dir) (k : ℤ)
    {ι : Type} [Fintype ι] (c : ι → ℝ) (l : ι → Label) (x : ι → Site)
    (hx : ∀ i, k + 2 ≤ level v (x i)) :
    0 ≤ ∑ i, ∑ j, c i * c j * corr β ν A (mirror v (l i)) (l j) (x j - reflect v k (x i)) :=
  (isMirrored hr).corr_positive v k c l x hx

/-- The bilinear form of the kernel from a bound of the mean squares. -/
theorem corr_form_of (ht : IsTranslationInvariant ν) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ (l : Label) (P : Finset Site) (f : Site → ℝ),
      (∫ σ, (∑ x ∈ P, f x * link β (A l.1) l.2 x σ)^2 ∂ν.toMeasure) ≤ D * ∑ x ∈ P, f x ^ 2)
    (l m : Label) (P Q : Finset Site) (f g : Site → ℝ) :
    |∑ x ∈ P, ∑ y ∈ Q, f x * g y * corr β ν A l m (y - x)| ≤
      D * (Real.sqrt (∑ x ∈ P, f x^2) * Real.sqrt (∑ y ∈ Q, g y^2)) := by
  let F (l : Label) (P : Finset Site) (f : Site → ℝ) (σ : SpinConfiguration N) : ℝ :=
    ∑ x ∈ P, f x * link β (A l.1) l.2 x σ
  have hF (l P f) : Continuous (F l P f) :=
    continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_link _ _ _ _)
  have he : ∑ x ∈ P, ∑ y ∈ Q, f x * g y * corr β ν A l m (y - x) =
      ∫ σ, F l P f σ * F m Q g σ ∂ν.toMeasure := by
    have hq (σ : SpinConfiguration N) : F l P f σ * F m Q g σ = ∑ x ∈ P, ∑ y ∈ Q, f x * g y *
        (link β (A l.1) l.2 x σ * link β (A m.1) m.2 y σ) := by
      simp only [F, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    have hi (x y : Site) : Integrable (fun σ => f x * g y *
        (link β (A l.1) l.2 x σ * link β (A m.1) m.2 y σ)) ν.toMeasure :=
      (integrable ((continuous_link _ _ _ _).mul (continuous_link _ _ _ _))).const_mul _
    simp only [hq]
    rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum _ fun y _ => hi x y]
    exact Finset.sum_congr rfl fun y _ => by
      rw [integral_const_mul, integral_link_mul ht]
  rw [he]
  refine (abs_integral_mul_le (hF l P f) (hF m Q g)).trans ((mul_le_mul
    (Real.sqrt_le_sqrt (hb l P f)) (Real.sqrt_le_sqrt (hb m Q g)) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul hD, Real.sqrt_mul hD]
  linear_combination (Real.sqrt (∑ x ∈ P, f x^2) * Real.sqrt (∑ y ∈ Q, g y^2)) *
    Real.mul_self_sqrt hD

theorem corr_form (hβ : 0 < β) (hν : IsPhase β ν) (hA : ∀ b, (A b).adjoint = -A b)
    (hM : ∀ b, ‖A b‖^2 ≤ M) (l m : Label) (P Q : Finset Site) (f g : Site → ℝ) :
    |∑ x ∈ P, ∑ y ∈ Q, f x * g y * corr β ν A l m (y - x)| ≤
      β * M * (Real.sqrt (∑ x ∈ P, f x^2) * Real.sqrt (∑ y ∈ Q, g y^2)) :=
  corr_form_of hν.stationary (mul_nonneg hβ.le ((sq_nonneg _).trans (hM true)))
    (fun l P f => (integral_link_sq_le hβ hν (hA l.1) l.2 P f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hM l.1) hβ.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    l m P Q f g

/-- The kernel of a state with positive reflections and bounded mean squares. -/
theorem IsMirrored.isPositive (hr : IsMirrored ν) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ (l : Label) (P : Finset Site) (f : Site → ℝ),
      (∫ σ, (∑ x ∈ P, f x * link β (A l.1) l.2 x σ)^2 ∂ν.toMeasure) ≤ D * ∑ x ∈ P, f x ^ 2) :
    IsPositive (corr β ν A) mirror D where
  invol v l := Prod.ext rfl (turn_turn v l.2)
  symm := corr_symm hr.stationary
  mirror := hr.corr_mirror
  positive v k {ι} [Fintype ι] c l x hx := hr.corr_positive v k c l x hx
  nonneg := hD
  form := corr_form_of hr.stationary hD hb

theorem isPositive_corr (hβ : 0 < β) (hν : IsPhase β ν) (hA : ∀ b, (A b).adjoint = -A b)
    (hM : ∀ b, ‖A b‖^2 ≤ M) : IsPositive (corr β ν A) mirror (β * M) := by
  have hr := QuantumFieldTheory.SpinField.OrderedPhase.reflectionPositive_of_maximal hβ
    hν.stationary hν.gibbs hν.length
  exact
    { invol := fun v l => Prod.ext rfl (turn_turn v l.2)
      symm := corr_symm hν.stationary
      mirror := corr_mirror hr
      positive := fun v k {ι} [Fintype ι] c l x hx => corr_positive hr v k c l x hx
      nonneg := mul_nonneg hβ.le ((sq_nonneg _).trans (hM true))
      form := corr_form hβ hν hA hM }

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
