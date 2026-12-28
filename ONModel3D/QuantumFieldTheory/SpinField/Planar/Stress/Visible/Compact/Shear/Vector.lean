module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Shear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Eigen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

/-!
# Testing a radial stress vector

After inversion of a magnetic word, the weight in the exterior
formula becomes the size of the original word. The dilation identity
follows independently from the exact energy of the stress vector.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial Stress.Geometry
open scoped Topology ContDiff RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M₁ : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2} {Δ B : ℝ}
    {n : ℕ} {x : Config 2 n} {A : Tensor}

theorem inverse_exterior (hx : Good x) (i : Fin n) :
    1 < radius ((inversion ∘ x) i) := by
  rw [Function.comp_apply, inv_radius (hx.2.1 i)]
  exact one_lt_inv₀ (radius_pos (hx.2.1 i)) |>.mpr (hx.2.2 i)

theorem single_inverse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hx : Good x) :
    Shear.single K₀ Δ B A l (0,inversion ∘ x) =
      size Δ x * ⟪Shear.stressState (magneticExtension K₀) Δ B A,
        state (magneticExtension K₀) Δ l x⟫ := by
  rw [Shear.single_external hν hS h A B l (Insertion.Radial.inv_injective.comp hx.1) (inverse_exterior hx)]
  have he : inversion ∘ inversion ∘ x = x := funext fun i => inv_twice (x i)
  simp only [external, Word.scale, he, size]
  rfl

/-- Polarization linearity holds for the strong radial limits themselves. -/
def stressLinear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ)
    (B : ℝ) : Tensor →ₗ[ℝ] Space (magneticExtension K₀) Δ where
  toFun := Shear.stressState (magneticExtension K₀) Δ B
  map_add' A D := by
    refine tendsto_nhds_unique (Shear.strong_of_scaling hν hS h (A+D) B)
      (((Shear.strong_of_scaling hν hS h A B).add
        (Shear.strong_of_scaling hν hS h D B)).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    simp only [Shear.splitState, dite_eq_left (And.intro ht.1 ht.2), combine, coefficient,
      weight_add, mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' t A := by
    refine tendsto_nhds_unique (Shear.strong_of_scaling hν hS h (t • A) B)
      (((Shear.strong_of_scaling hν hS h A B).const_smul t).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with u hu
    simp only [Shear.splitState, dite_eq_left (And.intro hu.1 hu.2), combine, coefficient,
      weight_smul, Finset.smul_sum, smul_smul, mul_left_comm t]

theorem tensor_dilation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M₁ W K₀ Δ)
    (B : ℝ) (l : Fin n → Fin 2) (hx : Good x) (a b : Fin 3) :
    ⟪tensor K₀ Δ B a b, D (magneticExtension K₀) Δ l x⟫ =
      3 * ⟪tensor K₀ Δ B a b, state (magneticExtension K₀) Δ l x⟫ := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun m l x _ => congrFun (magneticExtension_spin K₀ m l) x) hc
  have he : Eigen (magneticExtension K₀) Δ 3 (tensor K₀ Δ B a b) := by
    intro t ht
    rw [Real.rpow_ofNat]
    exact tensor_eigen hν hS h B ht a b
  have hw := he.weak hc hb (raw (hx.word l))
  rw [D₀, lin_raw, lift_raw, vector_eq_state] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.Single
end
