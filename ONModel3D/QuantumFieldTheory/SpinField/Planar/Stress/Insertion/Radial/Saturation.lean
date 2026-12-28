module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Angular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Family

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

/-! Vanishing of the contracted first descendant at the spin-two threshold. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

open StressTensor.Unitarity
open Stress.Visible.Spin

private theorem column_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Angular E} {q : Family E} (h : Covariant A q) (j : Fin 3) :
    A.L (q 0 j,q 1 j,q 2 j) = (-3:ℝ) • (q 0 j,q 1 j,q 2 j) := by
  have ht := h.traceless
  rw [Fin.sum_univ_three] at ht
  have ht' : q 2 2 = -(q 0 0 + q 1 1) := eq_neg_of_add_eq_zero_right ht
  rw [Angular.L_apply]
  fin_cases j <;> apply Prod.ext
  all_goals
    try apply Prod.ext
  all_goals
    simp [h.X,h.Y,h.Z,action,ht',h.symmetric 1 0,h.symmetric 2 1,h.symmetric 2 0]
    module

theorem raised_adjoint (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (i : Fin 3) (p : Raw) (x : Space G Δ) :
    ⟪raised G Δ ht.radius i x, lift G Δ p⟫_ℝ = ⟪flow G Δ t x,K₀ G Δ i p⟫_ℝ := by

  refine (dense_lift G Δ).induction_on
    (p := fun z => ⟪raised G Δ ht.radius i z, lift G Δ p⟫_ℝ =
      ⟪flow G Δ t z,K₀ G Δ i p⟫_ℝ)
    x (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => ?_)
  rw [raised_lift hc hb hu ht, adjoint₀ hc, lift_shrink, flow_lift hc hb ht.radius]


theorem displacement_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {q : Family (Primary G Δ 3)} (hq : Covariant (angles hc hb 3) q)
    (ht : Regular t) (j : Fin 3) :
    displacement ht.radius (q 0 j,q 1 j,q 2 j) = 0 := by
  apply norm_eq_zero.mp
  have he := displacement_norm hc hb ht (q 0 j,q 1 j,q 2 j)
  rw [column_eigen hq, Angular.pair_smul_right,neg_mul,add_neg_cancel,mul_zero] at he
  exact sq_eq_zero_iff.mp he

theorem divergence (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    {q : Family (Primary G Δ 3)} (hq : Covariant (angles hc hb 3) q)
    (j : Fin 3) (f : Raw) :
    (∑ i, ⟪(q i j).val,K₀ G Δ i f⟫_ℝ) = 0 := by
  obtain ⟨r,hr⟩ := exists_regular
  have he := congrArg (fun u => ⟪u,lift G Δ f⟫_ℝ) (displacement_zero hc hb hq hr j)
  have hd (i : Fin 3) : flow G Δ r (q i j).val = r^(3:ℝ) • (q i j).val :=
    (q i j).property.1 r hr.radius
  simp only [displacement, inner_add_left, inner_zero_left, raised_adjoint hc hb
    (transverse_bound hc hb) hr, hd, real_inner_smul_left, ← mul_add] at he
  rw [Fin.sum_univ_three]
  exact (mul_eq_zero.mp he).resolve_left (Real.rpow_pos_of_pos hr.radius.1 _).ne'

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
