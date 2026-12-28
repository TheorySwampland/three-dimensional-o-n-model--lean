module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Factor

/-! # The even part of the two pinned readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D : ℝ} {J V W : Finset Site} {p r : Site → ℝ}

theorem Bounds.even_read_le [IsFiniteMeasure ν] (h : Bounds ν H Hπ C)
    (hp : ∀ i ∈ V, 0 ≤ p i) :
    (∫ ω, (read H V p ω + read Hπ V p ω)^2 ∂ν) ≤
      C * ∑ i ∈ V, ∑ j ∈ V, p i * p j * ((1 + ‖i-j‖)⁻¹)^2 := by
  let D := fun i ω => H i ω + Hπ i ω - 2
  have hb (i : Site) : Bounded (D i) :=
    ((h.bounded i).add (h.bounded_pi i)).sub (Bounded.const 2)
  have hi (i j : Site) : Integrable (fun ω => p i * p j * (D i ω * D j ω)) ν :=
    (((hb i).mul (hb j)).const_mul _).integrable ν
  have he (ω : Ω) : (read H V p ω + read Hπ V p ω)^2 =
      ∑ i ∈ V, ∑ j ∈ V, p i * p j * (D i ω * D j ω) := by
    rw [read, read, ← Finset.sum_add_distrib, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold D
    ring
  simp only [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi' => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.even_le i j) (mul_nonneg (hp i hi')
    (hp j hj))).trans_eq ?_
  rw [div_eq_mul_inv, inv_pow]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
