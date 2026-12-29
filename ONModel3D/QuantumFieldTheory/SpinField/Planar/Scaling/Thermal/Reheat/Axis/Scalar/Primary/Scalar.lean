module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Unitarity

/-! The zero divergence descendant of a weak vector of energy two
forces the lowering components of the energy-three scalar to vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

theorem lowest_of_vector {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {x : Space G Δ}
    {q : Fin 3 → Space G Δ} (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : Eigen G Δ 3 x) (hq : Stress.WardFlux.WeakVector G Δ 2 q)
    (hl : ∀ i, Lowers i x (q i)) : Lowest x := by
  obtain ⟨t, ht⟩ := exists_regular
  have hu := transverse_bound hc hb
  have hsum : (∑ i : Fin 3, raised G Δ ht.radius i (q i)) = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    simpa only [sub_self, mul_zero, zero_mul] using weak_norm hq hc hb hu ht
  have hpair (i : Fin 3) (y : Space G Δ) :
      ⟪x, raised G Δ ht.radius i y⟫_ℝ = ⟪q i, flow G Δ t y⟫_ℝ := by
    refine (dense_lift G Δ).induction_on (p := fun y =>
      ⟪x, raised G Δ ht.radius i y⟫_ℝ = ⟪q i, flow G Δ t y⟫_ℝ)
      y (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    rw [raised_lift hc hb hu ht, flow_lift hc hb ht.radius, ← lift_shrink G Δ ht.radius]
    exact (hl i (shrink Δ ht.radius f)).symm
  have hterm (i : Fin 3) :
      ⟪x, raised G Δ ht.radius i (q i)⟫_ℝ = t^(2:ℝ) * ‖q i‖^2 := by
    have he : Eigen G Δ 2 (q i) := by
      simpa only [show (3:ℝ)-1 = 2 by norm_num] using (hl i).eigen hc hb hx
    rw [hpair, he t ht.radius, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorms : (∑ i : Fin 3, ‖q i‖^2) = 0 := by
    have he : t^(2:ℝ) * (∑ i : Fin 3, ‖q i‖^2) = 0 := by
      rw [Finset.mul_sum]
      simpa only [inner_sum, hterm, inner_zero_right] using
        congrArg (fun y : Space G Δ => ⟪x, y⟫_ℝ) hsum
    exact (mul_eq_zero.mp he).resolve_left (Real.rpow_pos_of_pos ht.radius.1 _).ne'
  have hzero (i : Fin 3) : q i = 0 := by
    have he : ‖q i‖^2 ≤ ∑ j : Fin 3, ‖q j‖^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg ‖q j‖) (Finset.mem_univ i)
    rw [hnorms] at he
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (he.antisymm (sq_nonneg _)))
  intro i f
  rw [← hl i f, hzero i, inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
