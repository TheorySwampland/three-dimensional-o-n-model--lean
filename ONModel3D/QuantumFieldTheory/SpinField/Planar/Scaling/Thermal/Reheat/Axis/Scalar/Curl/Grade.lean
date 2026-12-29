module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Eigen

/-! Compressed translations raise the radial degree by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open QFTInfra.CFT
open Stress.Insertion.Radial

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d r : ℝ} {x : Space G Δ}

theorem raised_eigen (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) (hx : Eigen G Δ d x) (i : Fin 3) :
    Eigen G Δ (d + 1) (raised G Δ hr.radius i x) := by
  intro t ht
  let R := raised G Δ hr.radius i
  let D := Stress.Insertion.Radial.flow G Δ t
  have hcomm : D (R x) = t • R (D x) := by
    refine (dense_lift G Δ).induction_on (p := fun v => D (R v) = t • R (D v))
      x (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
    have hu := transverse_bound hc hb
    dsimp only [D, R]
    rw [raised_lift hc hb hu hr, flow_P hc hb ht, flow_lift hc hb ht,
      ← lift_shrink G Δ ht, raised_lift hc hb hu hr, shrink_mul, shrink_mul,
      shrink_congr Δ (ht.mul hr.radius) (hr.radius.mul ht) (mul_comm t r)]
  change D (R x) = t ^ (d + 1) • R x
  have hD : D x = t ^ d • x := hx t ht
  rw [hcomm, hD, map_smul, smul_smul, Real.rpow_add ht.1, Real.rpow_one, mul_comm t]

theorem sum_raised (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) {T : Fin 3 → Fin 3 → Space G Δ}
    (hT : ∀ i j, Eigen G Δ 3 (T i j)) (j : Fin 3) :
    Eigen G Δ 4 (∑ i, raised G Δ hr.radius i (T i j)) := by
  intro t ht
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Eigen G Δ 4 (raised G Δ hr.radius i (T i j)) := by
    rw [show (4 : ℝ) = 3 + 1 by norm_num]
    exact raised_eigen hc hb hr (hT i j) i
  exact hi t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
