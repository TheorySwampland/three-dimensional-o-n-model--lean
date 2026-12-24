module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Current
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Level

/-! Reflection positivity of the twist kernel in coordinate planes. A
current across the plane changes sign under the reflection, a tangential
current does not. No reflected pair touches the contact term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open MeasureTheory Ward
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState ReflectionPositive IsLocalL2
  axisReflection diagonalReflection)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

theorem reflected_form {half : Set Site} {θ : Site → Site}
    (h : ReflectionPositive ν.toMeasure half θ) (hθ : Continuous fun σ : SpinConfiguration N => σ ∘ θ)
    {ι : Type} (S : Finset ι) (J : ι → SpinConfiguration N → ℝ) (hJ : ∀ i, Continuous (J i))
    (A : ι → Finset Site) (hd : ∀ i, DependsOn (J i) (A i)) (hA : ∀ i ∈ S, ∀ x ∈ A i, x ∈ half) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, ∫ σ, J i (σ ∘ θ) * J j σ ∂ν.toMeasure := by
  classical
  let F (σ : SpinConfiguration N) := ∑ i ∈ S, J i σ
  have hF : Continuous F := continuous_finsetSum _ fun i _ => hJ i
  have hl : IsLocalL2 ν.toMeasure (S.biUnion A : Finset Site) F := by
    refine ⟨hF.measurable, ?_, fun σ τ hs => Finset.sum_congr rfl fun i hi => hd i fun x hx => ?_⟩
    · exact hF.memLp_of_hasCompactSupport (.of_compactSpace _)
    · exact hs x (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩))
  refine (h _ (Finset.finite_toSet _) (fun x hx => ?_) F hl).trans_eq ?_
  · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    exact hA i hi x hx
  · have hi (i j : ι) : Integrable (fun σ => J i (σ ∘ θ) * J j σ) ν.toMeasure :=
      integrable_of_continuous (((hJ i).comp hθ).mul (hJ j))
    simp only [F, Finset.sum_mul_sum]
    rw [Finset.sum_comm, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => ?_]
      · simp only [mul_comm]
      · simpa only [mul_comm] using hi j i
    · simpa only [mul_comm] using hi j i

theorem current_dependsOn (i : Fin 3) (x : Site) :
    DependsOn (current (N := N) β T i x) ({x, x + Pi.single i 1} : Finset Site) := by
  intro σ τ h
  unfold current
  rw [h x (by simp), h (x + Pi.single i 1) (by simp)]

theorem continuous_reindex (θ : Site → Site) :
    Continuous fun σ : SpinConfiguration N => σ ∘ θ :=
  continuous_pi fun x => continuous_apply (θ x)

theorem twist_off {i j : Fin 3} {x : Site} (h : ¬(i = j ∧ x = 0)) :
    twist β ν T T i j x = -pairing β ν T T i j x := by
  rw [twist_eq, ite_eq_right h, zero_sub]

private theorem level_ne_zero {x y : Site} (hx : 0 ≤ x 0) (hy : 0 ≤ y 0) :
    (![x 0 + y 0 + 1, y 1 - x 1, y 2 - x 2] : Site) ≠ 0 := by
  intro h
  have : x 0 + y 0 + 1 = 0 := congrFun h 0
  omega

variable (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)

include hr hT in
/-- Positivity for the current perpendicular to a coordinate plane. -/
theorem normal_positive : LevelPositive (twist β ν T T 0 0) := by
  intro ι S x hx a
  have h := reflected_form (hr.axis 0 0) (continuous_reindex _) S
    (fun i σ => a i * current β T 0 (x i) σ)
    (fun i => continuous_const.mul (continuous_current 0 (x i)))
    (fun i => {x i, x i + Pi.single 0 1}) (fun i σ τ hs => by
      dsimp only
      rw [current_dependsOn 0 (x i) hs])
    (fun i hi z hz => by
      have := hx i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp <;> omega)
  refine h.trans_eq (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_)
  rw [twist_off fun h => level_ne_zero (hx i hi) (hx j hj) h.2]
  have he (σ : SpinConfiguration N) : current β T 0 (x i) (σ ∘ axisReflection 0 0) =
      -current β T 0 (axisReflection 0 0 (x i) - Pi.single 0 1) σ := by
    have hs : axisReflection 0 0 (x i + Pi.single 0 1) =
        axisReflection 0 0 (x i) - Pi.single 0 1 := by
      funext l
      fin_cases l <;> simp [axisReflection]
      ring
    unfold current
    rw [Function.comp_apply, Function.comp_apply, hs, sub_add_cancel, skew_swap hT, mul_neg]
  simp only [he, mul_neg, neg_mul, mul_mul_mul_comm]
  rw [integral_neg, integral_const_mul, integral_currents hr.stationary]
  congr 3
  funext l
  fin_cases l <;> simp [axisReflection]
  ring

include hr in
/-- Positivity for a current parallel to a coordinate plane. -/
theorem tangent_positive : LevelPositive fun z => -twist β ν T T 1 1 z := by
  intro ι S x hx a
  have h := reflected_form (hr.axis 0 (-1)) (continuous_reindex _) S
    (fun i σ => a i * current β T 1 (x i) σ)
    (fun i => continuous_const.mul (continuous_current 1 (x i)))
    (fun i => {x i, x i + Pi.single 1 1}) (fun i σ τ hs => by
      dsimp only
      rw [current_dependsOn 1 (x i) hs])
    (fun i hi z hz => by
      have := hx i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp <;> omega)
  refine h.trans_eq (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_)
  beta_reduce
  rw [twist_off fun h => level_ne_zero (hx i hi) (hx j hj) h.2, neg_neg]
  have he (σ : SpinConfiguration N) : current β T 1 (x i) (σ ∘ axisReflection 0 (-1)) =
      current β T 1 (axisReflection 0 (-1) (x i)) σ := by
    have hs : axisReflection 0 (-1) (x i + Pi.single 1 1) =
        axisReflection 0 (-1) (x i) + Pi.single 1 1 := by
      funext l
      fin_cases l <;> simp [axisReflection]
    unfold current
    rw [Function.comp_apply, Function.comp_apply, hs]
  simp only [he, mul_mul_mul_comm]
  rw [integral_const_mul, integral_currents hr.stationary]
  congr 2
  funext l
  fin_cases l <;> simp [axisReflection]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
