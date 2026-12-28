module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Recovery

/-! Finite magnetic records partition the spin configurations.
The conditional mean is assigned the value zero on every null atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cell

open Critical MeasureTheory Filter
local notation "Ω" => SpinConfiguration 2

abbrev Row (j : ℕ) := Fin j → Bool

def read (b : ℕ → Cut) (j : ℕ) (ω : Field 2) : Row j :=
  fun i => bits b ω i.val

def atom (b : ℕ → Cut) (j : ℕ) (F : Ω → Field 2) (r : Row j) : Set Ω :=
  {σ | read b j (F σ) = r}

def mean (ν : ProbabilityMeasure Ω) (b : ℕ → Cut) (j : ℕ)
    (F : Ω → Field 2) (X : Ω → ℝ) (r : Row j) : ℝ :=
  (∫ σ in atom b j F r, X σ ∂ν.toMeasure) / ν.toMeasure.real (atom b j F r)

variable (ν : ProbabilityMeasure Ω) (b : ℕ → Cut) (j : ℕ)
    {F : Ω → Field 2} {X : Ω → ℝ}

theorem measurable_bits (b : ℕ → Cut) : Measurable (bits b) := by
  refine Measurable.of_eval fun i => ?_
  have he : (fun ω => bits b ω i) = fun ω : Field 2 =>
      if ω (b i).test < (b i).level then true else false := by
    funext ω
    by_cases h : ω (b i).test < (b i).level <;> simp [bits,h]
  rw [he]
  exact Measurable.ite (measurableSet_lt (continuous_eval_const (b i).test).measurable
    measurable_const) measurable_const measurable_const

theorem measurable_read : Measurable (read b j) :=
  Measurable.of_eval fun i => (measurable_pi_apply i.val).comp (measurable_bits b)

theorem measurable_atom (hF : Measurable F) (r : Row j) :
    MeasurableSet (atom b j F r) :=
  ((measurable_read b j).comp hF) (measurableSet_singleton r)

theorem partition (F : Ω → Field 2) : (⋃ r, atom b j F r) = Set.univ :=
  Set.eq_univ_of_forall fun σ => Set.mem_iUnion.mpr ⟨read b j (F σ),rfl⟩

theorem disjoint (F : Ω → Field 2) : Pairwise (Function.onFun Disjoint (atom b j F)) := by
  intro r s hrs
  exact Set.disjoint_left.mpr fun _ hr hs => hrs (Eq.trans (Eq.symm hr) hs)

theorem residual_eq (F : Ω → Field 2) (X : Ω → ℝ) (σ : Ω) :
    residual ν b j F X σ = X σ - mean ν b j F X (read b j (F σ)) := by
  simp only [residual,mean,atom,read,funext_iff]

theorem measurable_row (hF : Measurable F) (g : Row j → ℝ) :
    Measurable fun σ => g (read b j (F σ)) :=
  (measurable_of_finite g).comp ((measurable_read b j).comp hF)

theorem measurable_residual (hF : Measurable F) (hX : Measurable X) :
    Measurable (residual ν b j F X) := by
  rw [show residual ν b j F X = fun σ => X σ - mean ν b j F X (read b j (F σ)) from
    funext (residual_eq ν b j F X)]
  exact hX.sub (measurable_row b j hF _)

theorem mean_null (F : Ω → Field 2) (X : Ω → ℝ) {r : Row j}
    (h : ν.toMeasure (atom b j F r) = 0) :
    mean ν b j F X r = 0 := by
  simp [mean,Measure.real,h]

theorem mean_mem (F : Ω → Field 2) (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) (r : Row j) :
    mean ν b j F X r ∈ Set.Icc (0:ℝ) 1 := by
  by_cases hr : ν.toMeasure (atom b j F r) = 0
  · rw [mean_null ν b j F X hr]
    exact ⟨le_rfl,zero_le_one⟩
  have hp : 0 < ν.toMeasure.real (atom b j F r) :=
    ENNReal.toReal_pos hr (measure_ne_top _ _)
  refine ⟨div_nonneg (integral_nonneg fun σ => (hx σ).1) hp.le,
    (div_le_iff₀ hp).mpr ?_⟩
  have hi : (∫ σ in atom b j F r, X σ ∂ν.toMeasure) ≤
      ∫ _ in atom b j F r, (1:ℝ) ∂ν.toMeasure :=
    integral_mono_of_nonneg (Eventually.of_forall fun σ => (hx σ).1)
      (integrable_const _) (Eventually.of_forall fun σ => (hx σ).2)
  simpa only [setIntegral_const,smul_eq_mul,mul_one,one_mul] using hi

theorem abs_residual (F : Ω → Field 2) (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) (σ : Ω) :
    |residual ν b j F X σ| ≤ 1 := by
  obtain ⟨h₀,h₁⟩ := mean_mem ν b j F hx (read b j (F σ))
  rw [residual_eq,abs_le]
  constructor <;> linarith only [h₀,h₁,(hx σ).1,(hx σ).2]

theorem integrable_residual (hF : Measurable F) (hX : Measurable X)
    (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) :
    Integrable (residual ν b j F X) ν.toMeasure :=
  Integrable.of_bound (measurable_residual ν b j hF hX).aestronglyMeasurable 1
    (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (abs_residual ν b j F hx σ))

theorem integrable_row (hF : Measurable F) (g : Row j → ℝ) :
    Integrable (fun σ => g (read b j (F σ))) ν.toMeasure :=
  Integrable.of_bound (measurable_row b j hF g).aestronglyMeasurable
    (∑ r, ‖g r‖) (Eventually.of_forall fun σ =>
      Finset.single_le_sum (f := fun r => ‖g r‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ (read b j (F σ))))

/-- In particular a zero-measure atom contributes zero. -/
theorem integral_atom (hF : Measurable F) (hX : Measurable X)
    (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) (r : Row j) :
    (∫ σ in atom b j F r, residual ν b j F X σ ∂ν.toMeasure) = 0 := by
  by_cases hr : ν.toMeasure (atom b j F r) = 0
  · rw [Measure.restrict_eq_zero.mpr hr,integral_zero_measure]
  have hp : 0 < ν.toMeasure.real (atom b j F r) :=
    ENNReal.toReal_pos hr (measure_ne_top _ _)
  have hi : Integrable X ν.toMeasure :=
    Integrable.of_bound hX.aestronglyMeasurable 1 (Eventually.of_forall fun σ =>
      by rw [Real.norm_eq_abs,abs_of_nonneg (hx σ).1]; exact (hx σ).2)
  have he : Set.EqOn (residual ν b j F X)
      (fun σ => X σ - mean ν b j F X r) (atom b j F r) := by
    intro σ hσ
    rw [residual_eq,show read b j (F σ) = r from hσ]
  rw [setIntegral_congr_fun (measurable_atom b j hF r) he,
    integral_sub hi.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul,
    mean,mul_div_cancel₀ _ hp.ne',sub_self]

theorem integral_mul (hF : Measurable F) (hX : Measurable X)
    (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) (g : Row j → ℝ) :
    (∫ σ, residual ν b j F X σ * g (read b j (F σ)) ∂ν.toMeasure) = 0 := by
  have hi : Integrable (fun σ => residual ν b j F X σ * g (read b j (F σ))) ν.toMeasure :=
    (integrable_row ν b j hF g).bdd_mul
      (measurable_residual ν b j hF hX).aestronglyMeasurable
      (Eventually.of_forall fun σ => (Real.norm_eq_abs _).trans_le (abs_residual ν b j F hx σ))
  have h := integral_iUnion_fintype (measurable_atom b j hF) (disjoint b j F)
    (fun _ => hi.integrableOn)
  rw [partition,setIntegral_univ] at h
  rw [h]
  refine Finset.sum_eq_zero fun r _ => ?_
  have he : Set.EqOn (fun σ => residual ν b j F X σ * g (read b j (F σ)))
      (fun σ => residual ν b j F X σ * g r) (atom b j F r) := by
    intro σ hσ
    exact congrArg (fun z => residual ν b j F X σ * g z) (show read b j (F σ) = r from hσ)
  rw [setIntegral_congr_fun (measurable_atom b j hF r) he,integral_mul_const,
    integral_atom ν b j hF hX hx r,zero_mul]

theorem centered (hF : Measurable F) (hX : Measurable X)
    (hx : ∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) :
    (∫ σ, residual ν b j F X σ ∂ν.toMeasure) = 0 := by
  simpa only [mul_one] using integral_mul ν b j hF hX hx (fun _ => 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Cell
end
