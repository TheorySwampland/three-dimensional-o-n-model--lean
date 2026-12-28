module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Matrix

/-!
# Uniqueness and covariance of the wall density

The difference of two representatives is itself an allowed scalar test
on the wall. Testing against that difference gives almost-everywhere
equality under the free cube law. Cubic covariance follows on the same
law by moving a signed permutation to the test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction Filter MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Construction (freeCube freeCube_cubic)

variable {n : ℕ} {c : Part} {X Y U : Observable} {L : Observable → Tensor}
  {d d' : SpinConfiguration 2 → Tensor}

theorem scalar_ae_eq_of_integrals {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {S : Set Site} (hX : IsScalarProbe X) (hx : DependsOn X S)
    (hY : IsScalarProbe Y) (hy : DependsOn Y S)
    (h : ∀ Z, IsScalarProbe Z → DependsOn Z S →
      (∫ σ, X σ * Z σ ∂μ.toMeasure) = ∫ σ, Y σ * Z σ ∂μ.toMeasure) :
    X =ᵐ[μ.toMeasure] Y := by
  have hd : DependsOn (X - Y) S := by
    intro σ τ e
    rw [Pi.sub_apply, Pi.sub_apply, hx e, hy e]
  have hb := (hX.sub hY).bounded
  have he : (∫ σ, (X - Y) σ * (X - Y) σ ∂μ.toMeasure) = 0 := by
    have hf (σ) : (X - Y) σ * (X - Y) σ =
        X σ * (X - Y) σ - Y σ * (X - Y) σ := sub_mul _ _ _
    simp only [hf]
    rw [integral_sub ((hX.bounded.mul hb).integrable μ) ((hY.bounded.mul hb).integrable μ),
      h _ (hX.sub hY) hd, sub_self]
  have hz := (integral_eq_zero_iff_of_nonneg (fun σ => mul_self_nonneg ((X - Y) σ))
    ((hb.mul hb).integrable μ)).mp he
  filter_upwards [hz] with σ hσ
  change (X σ - Y σ) * (X σ - Y σ) = 0 at hσ
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hσ)

namespace IsWallDensity

theorem dependsOn_entry (h : IsWallDensity c L n d) (i j : Fin 3) :
    DependsOn (fun σ => d σ i j) (box n : Set Site) :=
  fun _ _ e => congrArg (fun T : Tensor => T i j) ((h.support.mono (predictionWall_subset n)) e)

theorem unique (h : IsWallDensity c L n d) (h' : IsWallDensity c L n d') :
    d =ᵐ[(freeCube n).toMeasure] d' := by
  have he (i j : Fin 3) :
      (fun σ => d σ i j) =ᵐ[(freeCube n).toMeasure] (fun σ => d' σ i j) := by
    apply scalar_ae_eq_of_integrals (h.scalar i j) (h.dependsOn_entry i j) (h'.scalar i j)
      (h'.dependsOn_entry i j)
    exact fun X hX hx => (h.represents X hX hx i j).symm.trans (h'.represents X hX hx i j)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with σ hσ
  exact Matrix.ext fun i j => hσ i j

private theorem rotated_support (hx : DependsOn X (box n : Set Site))
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    DependsOn (fun σ => X (σ ∘ signedPermutation π (direction ∘ s))) (box n : Set Site) :=
  fun _ _ e => hx fun _ hx' => e _ (signedPermutation_mem_box π s hx')

/-- The signed-permutation transformation of the wall density holds
simultaneously in all entries, almost everywhere on the finite free law. -/
theorem rotate (h : IsWallDensity c L n d) (hL : IsTensorDual c U L)
    (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    ∀ᵐ σ ∂(freeCube n).toMeasure, d (σ ∘ signedPermutation π (direction ∘ s)) =
      (cubeMatrix π s).transpose * d σ * cubeMatrix π s := by
  let k (i j : Fin 3) :=
    (direction (s (π.symm i)) : ℝ) * (direction (s (π.symm j)) : ℝ)
  have he (i j : Fin 3) :
      (fun σ => d (σ ∘ signedPermutation π (direction ∘ s)) i j) =ᵐ[(freeCube n).toMeasure]
        (fun σ => k i j * d σ (π.symm i) (π.symm j)) := by
    apply scalar_ae_eq_of_integrals ((h.scalar i j).rotate π s)
      (rotated_support (h.dependsOn_entry i j) π s)
      ((h.scalar (π.symm i) (π.symm j)).smul (k i j)) _
    · intro X hX hx
      let t := s ∘ π.symm
      have hr := h.represents _ (hX.rotate π.symm t) (rotated_support hx π.symm t) i j
      rw [hL.rotate hX, show cubeMatrix π.symm t = (cubeMatrix π s).transpose from
        (cubeMatrix_transpose π s).symm, Matrix.transpose_transpose, cubeMatrix_pullback] at hr
      rw [integral_signedPermutation_mul (freeCube_cubic n) (h.scalar i j).bounded hX.bounded]
      rw [← hr, h.represents X hX hx]
      simp only [k, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    · intro σ τ e
      exact congrArg (k i j * ·) (h.dependsOn_entry (π.symm i) (π.symm j) e)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with σ hσ
  exact Matrix.ext fun i j => (hσ i j).trans (cubeMatrix_pullback π s (d σ) i j).symm

/-- The internal scalar domain is sufficient to identify a common signed
marginal on every set of sites contained in both support cubes. -/
theorem compatible {m : ℕ} (h : IsWallDensity c L n d) (h' : IsWallDensity c L m d')
    (hX : IsScalarProbe X) (hx : DependsOn X (box (min n m) : Set Site)) (i j : Fin 3) :
    (∫ σ, d σ i j * X σ ∂(freeCube n).toMeasure) =
      ∫ σ, d' σ i j * X σ ∂(freeCube m).toMeasure := by
  rw [← h.represents X hX (dependsOn_box_mono (min_le_left _ _) hx),
    ← h'.represents X hX (dependsOn_box_mono (min_le_right _ _) hx)]

end IsWallDensity
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
