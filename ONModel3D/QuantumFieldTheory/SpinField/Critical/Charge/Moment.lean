module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! The real quadratic term in the two opposite sources is twice the
single-axis two-point form. Exchanging the two axes suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate

variable {N : ℕ+} {T : Type} [Fintype T]

def axisSum (i : Fin N) (p : T → ℝ) (η : T → Spin N) : ℝ :=
  ∑ x, p x * (η x).val i

theorem continuous_axisSum (i : Fin N) (p : T → ℝ) : Continuous (axisSum i p) :=
  continuous_finsetSum _ fun x _ => ((EuclideanSpace.proj i).continuous.comp
    (continuous_subtypeVal.comp (continuous_apply x))).const_mul _

theorem source_re (i j : Fin N) (p : T → ℝ) (η : T → Spin N) :
    (source i j p η).re = axisSum i p η := by
  simp [source,axisSum,coord,Complex.re_sum]

theorem source_im (i j : Fin N) (p : T → ℝ) (η : T → Spin N) :
    (source i j p η).im = axisSum j p η := by
  simp [source,axisSum,coord,Complex.im_sum]

theorem source_pair_re (i j : Fin N) (p q : T → ℝ) (η : T → Spin N) :
    (source i j p η * conj (source i j q η)).re =
      axisSum i p η * axisSum i q η + axisSum j p η * axisSum j q η := by
  simp [Complex.mul_re,source_re,source_im]

theorem integral_axisSum_mul (ν : ProbabilityMeasure (T → Spin N)) (i : Fin N) (p q : T → ℝ) :
    (∫ η, axisSum i p η * axisSum i q η ∂ν.toMeasure) =
      ∑ x, ∑ y, p x * q y * ∫ η, (η x).val i * (η y).val i ∂ν.toMeasure := by
  let H (x y : T) (η : T → Spin N) := p x * q y * ((η x).val i * (η y).val i)
  have h (x : T) : Continuous fun η : T → Spin N => (η x).val i :=
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))
  have hi (x y) : Integrable (H x y) ν.toMeasure :=
    ((h x).mul (h y)).integrable_of_hasCompactSupport (.of_compactSpace _) |>.const_mul _
  have he (η : T → Spin N) : axisSum i p η * axisSum i q η = ∑ x, ∑ y, H x y η := by
    rw [axisSum,axisSum,Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ (fun y _ => hi x y))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => hi x y)]
  simp only [H,integral_const_mul]

variable [AddCommGroup T]

theorem integral_torusLaw_rotate (β : ℝ) (π : Site →+ T)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (F : (T → Spin N) → ℝ) :
    (∫ η, F (fun x => rotateSpin U (η x)) ∂(torusLaw N β π).toMeasure) =
      ∫ η, F η ∂(torusLaw N β π).toMeasure := by
  let R : (T → Spin N) ≃ₜ (T → Spin N) := Homeomorph.piCongrRight fun _ => rotateSpin U
  have hr : MeasurePreserving R (spinProduct N T) (spinProduct N T) :=
    measurePreserving_pi _ _ (f := fun _ => rotateSpin U) (fun _ => rotateSpin_measurePreserving U)
  have hw (η : T → Spin N) : torusWeight β π (R η) = torusWeight β π η := by
    have he (x : T) : (R η x).val = U (η x).val := rfl
    simp only [torusWeight,torusEnergy,he,U.inner_map_map]
  have he := hr.integral_comp R.measurableEmbedding (fun η => F η * torusWeight β π η)
  simp only [hw] at he
  rw [integral_torusLaw,integral_torusLaw]
  exact congrArg (· / torusPartition N β π) he

theorem integral_source_pair (β : ℝ) (π : Site →+ T) (i j : Fin N) (p q : T → ℝ) :
    (∫ η, (source i j p η * conj (source i j q η)).re ∂(torusLaw N β π).toMeasure) =
      2 * ∑ x, ∑ y, p x * q y *
        ∫ η, (η x).val i * (η y).val i ∂(torusLaw N β π).toMeasure := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hs (x : Spin N) : (rotateSpin U x).val i = x.val j := by
    change x.val (Equiv.swap i j i) = _
    rw [Equiv.swap_apply_left]
  have he := integral_torusLaw_rotate β π U (fun η => axisSum i p η * axisSum i q η)
  have hswap (η : T → Spin N) (r : T → ℝ) :
      axisSum i r (fun x => rotateSpin U (η x)) = axisSum j r η := by simp only [axisSum,hs]
  simp only [hswap] at he
  have hi (k : Fin N) : Integrable (fun η => axisSum k p η * axisSum k q η)
      (torusLaw N β π).toMeasure :=
    ((continuous_axisSum k p).mul (continuous_axisSum k q)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [source_pair_re]
  rw [integral_add (hi i) (hi j),he,← two_mul,integral_axisSum_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
