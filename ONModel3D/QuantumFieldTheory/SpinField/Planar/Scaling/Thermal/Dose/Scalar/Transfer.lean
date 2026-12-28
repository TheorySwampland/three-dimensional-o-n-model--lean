module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar.Double

/-! Uniform scalar transfer from a single distant-bond cancellation.
True changes of the critical thermal unit are kept at each step,
including for templates supported on a growing cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar

open Critical MeasureTheory NonGaussian Stress.Fixed

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {S : LatticeFamily} {f : RealTest} {s : Set ℝ}
  {r n j k K : ℕ} {α C U L ε : ℝ}

private theorem bracket (hr : 0 < r) (hj : r ≤ j) :
    ∃ i : ℕ, 2^i*r ≤ j ∧ j ≤ 2*(2^i*r) := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div hr').mpr (Nat.cast_le.mpr hj))
    (one_lt_two (α := ℝ))
  rw [pow_succ',div_lt_iff₀ hr',mul_assoc] at hi'
  exact ⟨i,by exact_mod_cast (le_div_iff₀ hr').mp hi,by exact_mod_cast hi'.le⟩

theorem Bound.all_scales (h : Bound ν k C U L) (ha : 0 < α) (hc : Choice ν α U L ε K)
    (hν : IsFreeBoundaryState betaChi ν) (hT : Test ν r F)
    (hr : k ≤ r) (hj : r ≤ j) :
    size ν j F ≤ (max 1 ((ε+U)*(1+L+L*U)) * (C*(K:ℝ)^3)) * size ν r F := by
  have hr' := h.threshold.trans hr
  have hX : 0 ≤ C * (K:ℝ)^3 * size ν r F :=
    mul_nonneg (mul_nonneg h.basic.le (by positivity)) (size_nonneg ..)
  rw [mul_assoc (max ..)]
  rcases le_total j (K*r) with h₁ | h₁
  · exact (h.start _ _ hr _ hj h₁ F hT).trans (le_mul_of_one_le_left hX (le_max_left ..))
  obtain ⟨i,hi,hi'⟩ := bracket (Nat.mul_pos hc.radius (show 0 < r by omega)) h₁
  have he := h.interval hc hν hT hr (Nat.le_mul_of_pos_left _ (by positivity))
    (h.stage ha hc hν hT hr i) hi hi'
  rw [← mul_assoc (ε+U)] at he
  exact he.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hX)

theorem transfer (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : Unit.OnClusters ν S f s)
    (he : ∀ e ∈ s, e < 11/4) (ht : Current.BoundedTwist)
    (ha : 0 < α) (hc : Eliminates ν α) :
    ∃ (k : ℕ) (D : ℝ), 0 < D ∧ ∀ l m, k ≤ l → l ≤ m → ∀ F : Observable, IsScalarProbe F →
      DependsOn F (box (l/2) : Set Site) → (∫ σ, F σ ∂ν.toMeasure) = 0 →
      prediction F m ≤ D * (Unit.p ν m / Unit.p ν l) * prediction F l := by
  obtain ⟨k,C,U,L,h⟩ := bound hν hS hf hs he ht
  obtain ⟨ε,K,hd⟩ := hc.choose ha h.unit h.test
  let D := max 1 ((ε+U)*(1+L+L*U)) * (C*(K:ℝ)^3)
  have hD : 0 < D := mul_pos (zero_lt_one.trans_le (le_max_left ..))
    (mul_pos h.basic (pow_pos (Nat.cast_pos.mpr hd.radius) _))
  refine ⟨k,D,hD,fun l m hl hm F hF hs he => ?_⟩
  have hh : size ν m F ≤ D * size ν l F :=
    h.all_scales ha hd hν ⟨hF,hs,he⟩ hl hm
  rw [size,div_le_iff₀ (Unit.p_pos hν m),size] at hh
  exact hh.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Scalar
