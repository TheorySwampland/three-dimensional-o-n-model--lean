module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Dilation

/-! The radial magnetic square is a finite weighted sum of split
three-point probes. The fixed shear reads a single matrix component,
with off-diagonal entries 1/2 in contrast to the unit shear in the square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Fixed Geometry
open scoped Topology

namespace Shear

variable {G : ScalarStressKernel 2 (Fin 2)} {P : Four} {Δ B h : ℝ}

private theorem shear_weight (s : Bool) :
    weight (polarization .shear) 0 s = 0 ∧
    weight (polarization .shear) 1 s = 0 ∧
    weight (polarization .shear) 2 s = (direction s : ℝ) / 2 := by
  simp [weight, axes, polarization, Matrix.trace, Fin.sum_univ_three]
  ring

/-- The four directions involving the third axis cancel term by term. -/
theorem split_shear (G : ScalarStressKernel 2 (Fin 2)) (Δ B h : ℝ) (t : Bool) (j : Fin 2) :
    splitStress G Δ B h (polarization .shear) 0
      ![.inl j, .inl j] ![unitDiagonal t, -unitDiagonal t] =
      -(3 * Δ) / (8 * Real.pi * B) * ((2 * h) ^ (2 * Δ - 3) / 2) *
        ∑ s : Bool, (direction s : ℝ) / 2 * ∑ i : Fin 2,
          G 4 ![.inl i, .inl i, .inl j, .inl j]
            ![h • unitDiagonal s, -(h • unitDiagonal s), unitDiagonal t, -unitDiagonal t] := by
  have h₀ (s : Bool) := (shear_weight s).1
  have h₁ (s : Bool) := (shear_weight s).2.1
  have h₂ (s : Bool) := (shear_weight s).2.2
  simp only [splitStress, Fin.sum_univ_three, h₀, h₁, h₂, zero_mul, Finset.sum_const_zero,
    zero_add, zero_sub, faceDirection_two]
  rfl

private theorem power (hh : 0 < h) (Δ : ℝ) :
    ((2 * h) ^ (2 * Δ - 3) / 2 * h ^ (-2 * Δ)) ^ 2 =
      2 ^ (2 * Δ - 3) / 2 * ((2 * h ^ 2) ^ (2 * Δ - 3) / 2) * h ^ (-4 * Δ) := by
  have hsq (u : ℝ) : (h ^ 2) ^ u = (h ^ u) ^ 2 := by
    rw [← Real.rpow_natCast_mul hh.le, mul_comm, Real.rpow_mul_natCast hh.le]
  have hw : h ^ (-4 * Δ) = (h ^ (-2 * Δ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hh.le]
    congr 1
    norm_num
    ring
  rw [Real.mul_rpow (by norm_num) hh.le, Real.mul_rpow (by norm_num) (sq_nonneg _), hsq, hw]
  ring

private theorem pair_correlator (hK : ConformalFour P Δ)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (hh : 0 < h) (h1 : h < 1) (s t : Bool) (i j : Fin 2) :
    G 4 ![.inl i, .inl i, .inl j, .inl j]
      ![h ^ 2 • unitDiagonal s, -(h ^ 2 • unitDiagonal s), unitDiagonal t, -unitDiagonal t] =
    h ^ (-4 * Δ) * P ![i, i, j, j] ![h⁻¹ • unitDiagonal s, -(h⁻¹ • unitDiagonal s),
      h • unitDiagonal t, -(h • unitDiagonal t)] := by
  have hl : (fun k => Sum.inl (β := Tensor) (![i, i, j, j] k)) =
      ![.inl i, .inl i, .inl j, .inl j] := by
    funext k
    fin_cases k <;> rfl
  rw [← hl]
  exact (hm ![i, i, j, j] _ (scaled_distinct hh h1 s t)).trans
    (scaled_four hK hh h1 s t _)

/-- The change of radius h ↦ h² absorbs both magnetic inversion factors.
Only the given order-four kernel occurs, at distinct configurations. -/
theorem square_identity (hK : ConformalFour P Δ)
    (hm : ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
      G 4 (.inl ∘ l) x = P l x)
    (B : ℝ) (hh : 0 < h) (h1 : h < 1) :
    -(3 * Δ) / (8 * Real.pi * B) * shearSquare P Δ h =
      2 ^ (2 * Δ - 3) / 2 * ∑ t : Bool, (direction t : ℝ) * ∑ j : Fin 2,
        splitStress G Δ B (h ^ 2) (polarization .shear) 0 ![.inl j, .inl j]
          ![unitDiagonal t, -unitDiagonal t] := by
  rw [shearSquare, power hh, Finset.sum_comm]
  simp only [split_shear, pair_correlator hK hm hh h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
