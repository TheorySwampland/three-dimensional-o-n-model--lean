module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Control

/-! A signed stencil annihilates the scalar and quadratic angular
moments. Apply it in the magnetic Hilbert space, then read the
remaining tensor with the ordered one-slot limit. Unit denominator
suffices for the angular estimate even when the requested B is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter Matrix Stress.Geometry Stress.Inversion ScalarStressKernel
open Splitting (symmetricPart symmetricPart_symm)

namespace Shear.Single

variable {K : Kernel 2} {Δ B : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

open Fixed (contraction)
open StressTensor.Primary (shear)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

include hν hS h

theorem angular (B : ℝ) : Inversion.Angular (ordered K Δ B) Δ := by
  intro n l y x hx
  rw [ordered_pair, ← ordered_pair K Δ 1]
  have hd : charge Δ 1 ≠ 0 := by
    have hp := one_half_pos.trans h.lower
    unfold charge
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (by positivity)
  obtain ⟨N, hN⟩ := form_matrix (polarized hν hS h 1) l hx (charge Δ 1)
  let v := Shear.reference
  refine angularAt_of_difference (e := v.val) N ?_
  intro u hu
  have hz := angular_stencil hν hS h 1 l hx ⟨u,hu⟩ v
  have hp := (splitting hν hS h 1 n l y x hx _ (shear_symm u v.val)).div_const (charge Δ 1)
  rw [hN, show contraction (shear u v.val) N =
      contraction (vecMulVec u u) N - contraction (vecMulVec v.val v.val) N by
    simp only [contraction, shear, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]] at hp
  have he := hz.add hp
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [signedRead, signed_stencil ⟨u,hu⟩ v (fun w => Inversion.pair (ordered K Δ 1) Δ l y x w r),
    splitStress_eq (ordered K Δ 1) Δ 1 hr, Inversion.read]
  simp only [Matrix.one_mulVec, mul_div_cancel_left₀ _ hd]
  ring

omit hν hS h in
theorem spin_similar (hc : (magneticExtension K).IsConformal (fun _ => Δ)) (B : ℝ)
    (i : Fin 2) (l : Fin n → Fin 2 ⊕ Tensor) :
    Similar (ordered K Δ B) Δ (Fin.cons (.inl i) l) := by
  intro y hy Q b r hQ hr
  have he := magnetic_similar hc _ (Fin.cons (.inl i) l) y hy Q b r hQ hr
  rw [Fin.comp_cons] at he ⊢
  exact he

theorem similar (B : ℝ) (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor) :
    Similar (ordered K Δ B) Δ l := by
  have hc := magneticExtension_conformal hν hS h
  cases m with
  | zero => exact magnetic_similar hc _ l
  | succ m =>
    rw [← Fin.cons_self_tail l]
    cases he : l 0 with
    | inl i => exact spin_similar hc B i _
    | inr A =>
      intro y hy Q b r hQ hr
      rw [← Fin.cons_self_tail y] at hy ⊢
      rw [Fin.comp_cons, Fin.comp_cons, scaling_head _ _ _ hr]
      exact similar_head (polarized hν hS h B) (splitting hν hS h B) (angular hν hS h B) A
        (fun i => spin_similar hc B i _) hy hQ b hr

end Shear.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
