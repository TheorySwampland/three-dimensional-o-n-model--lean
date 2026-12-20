module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Magnetization

/-! Dot-product two-point function of the full vector spin. There is no
division by the spin dimension and no subtraction of a disconnected part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def spinTwoPoint (ν : ProbabilityMeasure (SpinConfiguration N)) (x : Site) : ℝ :=
  ∫ σ, ⟪(σ 0).val,(σ x).val⟫_ℝ ∂ν.toMeasure

theorem continuous_spin_inner (N : ℕ+) (x y : Site) :
    Continuous fun σ : SpinConfiguration N => ⟪(σ x).val,(σ y).val⟫_ℝ :=
  (continuous_spin N x).inner (𝕜 := ℝ) (continuous_spin N y)

theorem integrable_spin_inner (ν : ProbabilityMeasure (SpinConfiguration N)) (x y : Site) :
    Integrable (fun σ => ⟪(σ x).val,(σ y).val⟫_ℝ) ν.toMeasure :=
  (continuous_spin_inner N x y).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem continuous_spinTwoPoint (N : ℕ+) (x : Site) :
    Continuous fun ν : ProbabilityMeasure (SpinConfiguration N) => spinTwoPoint ν x :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,continuous_spin_inner N 0 x⟩ : C(SpinConfiguration N,ℝ))

@[simp] theorem spinTwoPoint_zero (ν : ProbabilityMeasure (SpinConfiguration N)) :
    spinTwoPoint ν 0 = 1 := by
  simp [spinTwoPoint,norm_eq_of_mem_sphere]

theorem abs_spinTwoPoint_le_one (ν : ProbabilityMeasure (SpinConfiguration N)) (x : Site) :
    |spinTwoPoint ν x| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  filter_upwards with σ
  simpa only [norm_eq_of_mem_sphere,mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) (σ 0).val (σ x).val

theorem integral_spin_inner_eq (ht : IsTranslationInvariant ν) (x y : Site) :
    (∫ σ, ⟪(σ x).val,(σ y).val⟫_ℝ ∂ν.toMeasure) = spinTwoPoint ν (y-x) := by
  have he := integral_translate x ν (continuous_spin_inner N 0 (y-x))
  rw [(translationInvariant_iff _).mp ht x] at he
  simpa only [spinTwoPoint,shift,add_zero,add_sub_cancel] using he.symm

theorem spinTwoPoint_neg (ht : IsTranslationInvariant ν) (x : Site) :
    spinTwoPoint ν (-x) = spinTwoPoint ν x := by
  have h := integral_spin_inner_eq ht x 0
  rw [zero_sub] at h
  rw [← h,spinTwoPoint]
  exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)

/-- Second moment on any finite set, with arbitrary real coefficients. -/
theorem integral_norm_sq_spin_sum (ht : IsTranslationInvariant ν) (S : Finset Site)
    (c : Site → ℝ) :
    (∫ σ, ‖∑ x ∈ S, c x • (σ x).val‖^2 ∂ν.toMeasure) =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * spinTwoPoint ν (y-x) := by
  have hi (x y : Site) : Integrable (fun σ => c x * c y * ⟪(σ x).val,(σ y).val⟫_ℝ)
      ν.toMeasure := (integrable_spin_inner ν x y).const_mul _
  have he (σ : SpinConfiguration N) : ‖∑ x ∈ S, c x • (σ x).val‖^2 =
      ∑ x ∈ S, ∑ y ∈ S, c x * c y * ⟪(σ x).val,(σ y).val⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    simp only [inner_sum,real_inner_smul_left,inner_smul_right,← mul_assoc]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [mul_comm (c y) (c x)]
  simp only [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  apply Finset.sum_congr rfl
  intro x _
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  simp only [integral_const_mul,integral_spin_inner_eq ht]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
