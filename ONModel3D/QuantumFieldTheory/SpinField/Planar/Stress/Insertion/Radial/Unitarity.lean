module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Prim

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! The divergence descendant of a vector primary has squared norm
proportional to its energy minus two. Both differentiations used to
form that norm occur at a strictly interior radius. -/

open WardFlux

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d t : ℝ} {q : Fin 3 → Space G Δ}

theorem weak_row (h : WeakVector G Δ d q)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) (j : Fin 3) :
    (∑ i : Fin 3, ⟪raised G Δ ht.radius i (q i), raised G Δ ht.radius j (q j)⟫_ℝ) =
      2 * (d-2) * Real.exp (d * Real.log t)^2 * ‖q j‖^2 := by
  let c := Real.exp (d * Real.log t)
  have he (i : Fin 3) :
      ⟪raised G Δ ht.radius i (q i), raised G Δ ht.radius j (q j)⟫_ℝ =
        (if i = j then 2 * (d+1) * c^2 * ‖q j‖^2 else 0) - 2*c^2 * ‖q j‖^2 := by
    rw [weak_gram h hc hb hu ht, weak_eigen h hc hb ht.radius]
    by_cases hij : i = j
    · subst i
      simp only [spinAction,ite_true,sub_self,inner_zero_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,c]
      ring
    simp only [spinAction,ite_true,hij,ite_false,sub_zero,zero_mul,real_inner_smul_right,
      real_inner_self_eq_norm_sq,c]
    ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,c]
  ring

theorem weak_norm (h : WeakVector G Δ d q)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (ht : Regular t) :
    ‖∑ i : Fin 3, raised G Δ ht.radius i (q i)‖^2 =
      2 * (d-2) * Real.exp (d * Real.log t)^2 * ∑ j : Fin 3, ‖q j‖^2 := by
  rw [← real_inner_self_eq_norm_sq,inner_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [sum_inner]
    exact weak_row h hc hb hu ht j

theorem zero_of_transverse (h : WeakVector G Δ d q)
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hu : Transverse G Δ) (hd : d < 2) (a : Fin 3) : q a = 0 := by
  obtain ⟨t,ht⟩ := exists_regular
  by_contra hn
  have hsum : 0 < ∑ j : Fin 3, ‖q j‖^2 :=
    (sq_pos_of_pos (norm_pos_iff.mpr hn)).trans_le
      (Finset.single_le_sum (f := fun j => ‖q j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a))
  have hneg : 2 * (d-2) * Real.exp (d * Real.log t)^2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr hd))
      (sq_pos_of_pos (Real.exp_pos _))
  exact (sq_nonneg _).not_gt ((weak_norm h hc hb hu ht).trans_lt (mul_neg_of_neg_of_pos hneg hsum))

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
