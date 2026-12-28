module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Chord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Induction

/-!
# The angular form with magnetic spectators

The magnetic shear bound supplies the limits of the six-direction
measurements. Subtracting their linear projection leaves a signed
family of directions with zero constant and quadratic moments.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}

namespace Start
open Geometry Inversion Matrix ScalarStressKernel
open StressTensor.Primary (move)

open StressTensor.Primary (shear)
open Conservation (frame frame_orthogonal)

private theorem frames (hc : G.IsConformal (fun _ => Δ)) (n : ℕ)
    (l : Fin n → Fin 2 ⊕ Tensor) : Frames G l := by
  intro y hy
  simpa [Function.comp_def] using (hc.primary n l y hy).1 frame 0 1 frame_orthogonal one_pos

private theorem translates (hc : G.IsConformal (fun _ => Δ)) (n : ℕ)
    (l : Fin n → Fin 2 ⊕ Tensor) : Translates G l := by
  intro y hy b
  have he : transform (1 : Tensor) ∘ l = l := by
    funext i
    simp only [Function.comp_apply]
    cases l i <;> simp [transform]
  simpa [he] using (hc.primary n l y hy).1 1 b 1 (by simp) one_pos

private theorem magnetic_limit (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (ha : HighModes K) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor) {y : Config 2 n} {x : Point 2}
    (hx : Function.Injective (Fin.cons x y)) (u v : Shear.Direction) :
    Tendsto (fun h => signedRead (pair (magneticExtension K) Δ l y) x
      (stencil u v) (signedWeight u v) h / (2 * h) ^ 3) (𝓝[>] 0) (𝓝 0) :=
  signed_limit (fun m l p _ => congrFun (magneticExtension_spin K m l) p)
    hc hc.permutation hc.positive (frames hc) (translates hc)
    (fun m l _ p hp => (hc.primary m l p hp).2)
    (fun m l _ p hp => (hc.primary m l p hp).1) rfl hx _ _ (ha _ _ (stencil_cancels u v))

private theorem magnetic_form (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Shear.Subpower (shearSquare (K 4) Δ)) {n : ℕ} (l : Fin n → Fin 2)
    {y : Config 2 n} {x : Point 2} (hx : Function.Injective (Fin.cons x y)) :
    ∃ N : Tensor, ∀ A : Tensor, Tendsto (fun r =>
      splitStress (magneticExtension K) Δ (Shear.bareUnit Δ) r A x (.inl ∘ l) y)
      (𝓝[>] 0) (𝓝 (contraction A N)) := by
  let unit := Shear.bareUnit Δ
  let F := fun r => splitLinear (magneticExtension K) Δ unit r x (.inl ∘ l) y
  refine ⟨Matrix.of fun i j => Shear.single K Δ unit (Matrix.single i j 1) l (x, y), ?_⟩
  intro A
  have hA : A = ∑ i, ∑ j, A i j • (Matrix.single i j 1 : Tensor) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  have hlim := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    (Shear.tendsto_single hν hS h hb (Matrix.single i j 1) unit l
      (p := (x, y)) hx).const_mul (A i j)
  refine hlim.congr fun r => ?_
  change _ = F r A
  conv_rhs => rw [hA]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

/-- Orientation-dependent limits on a purely magnetic exterior. The
only hypothesis on the short-distance behavior concerns four spins. -/
theorem magnetic_angular (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hb : Shear.Subpower (shearSquare (K 4) Δ)) (ha : HighModes K)
    {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n} {x : Point 2}
    (hx : Function.Injective (Fin.cons x y)) :
    AngularAt (pair (magneticExtension K) Δ (.inl ∘ l) y) x := by
  obtain ⟨N, hN⟩ := magnetic_form hν hS h hb l hx
  let v := Shear.reference
  refine angularAt_of_difference (e := v.val) N ?_
  intro u hu
  have hz := magnetic_limit (magneticExtension_conformal hν hS h) ha (.inl ∘ l) hx ⟨u, hu⟩ v
  have hp := hN (shear u v.val)
  rw [show contraction (shear u v.val) N =
      contraction (vecMulVec u u) N - contraction (vecMulVec v.val v.val) N by
    simp only [contraction, shear, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]] at hp
  have he := hz.add hp
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  rw [signedRead, signed_stencil ⟨u, hu⟩ v
    (fun w => pair (magneticExtension K) Δ (.inl ∘ l) y x w r),
    splitStress_eq _ Δ _ hr, Inversion.read, Inversion.charge, Shear.bare_coefficient (one_half_pos.trans h.lower)]
  simp only [Matrix.one_mulVec, one_mul]
  ring

end Start

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
