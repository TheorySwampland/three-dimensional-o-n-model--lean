module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.GeneratorTurn

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! The first translation Gram form on one full primary energy space. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}


private theorem diagonal_zero (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (i : Fin 3) (f : Raw) : M₀ G Δ i i f = 0 := by
  have he (a : Word) : Word.M G Δ i i a = 0 := by
    have hz : Radial.angular a.point i i = 0 := by funext k; simp [Radial.angular]
    rw [Word.M,M,hz,map_zero]
  simp only [M₀, lin_combine,combine,he,smul_zero,Finset.sum_const_zero]

theorem primary_gram_raw (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : Regular t) (i j : Fin 3) (u : Primary G Δ d) (f : Raw) :
    ⟪raised G Δ ht.radius i u.val,P₀ G Δ j f⟫_ℝ =
      t^d * ((if i = j then 2 else 0) * d * ⟪u.val,lift G Δ f⟫_ℝ -
        2 * ⟪u.val,M₀ G Δ i j f⟫_ℝ) := by
  obtain ⟨he,hl⟩ := primary_mem.mp u.property
  have hu := transverse_bound hc hb
  rw [gram_first hc hb hu ht,hl.descend hc hb hu ht,inner_zero_left,zero_add]
  have hv : extend (S G Δ t) u.val = t^d • u.val := he _ ht.radius
  rw [hv,real_inner_smul_left,real_inner_smul_left,he.weak hc hb]
  ring

theorem primary_gram_diag (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : Regular t) (i : Fin 3) (u : Primary G Δ d) :
    ‖raised G Δ ht.radius i u.val‖^2 = 2 * (t^d)^2 * d * ‖u‖^2 := by
  have he (x : Space G Δ) :
      ⟪raised G Δ ht.radius i u.val,raised G Δ ht.radius i x⟫_ℝ =
        t^d * (2 * d * ⟪u.val,flow G Δ t x⟫_ℝ) := by
    refine (dense_lift G Δ).induction_on
      (p := fun v => ⟪raised G Δ ht.radius i u.val,raised G Δ ht.radius i v⟫_ℝ =
        t^d * (2 * d * ⟪u.val,flow G Δ t v⟫_ℝ))
      x (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => ?_)
    rw [raised_lift hc hb (transverse_bound hc hb) ht,primary_gram_raw hc hb ht,
      diagonal_zero,inner_zero_right,mul_zero,sub_zero,ite_eq_left rfl,lift_shrink,
      flow_lift hc hb ht.radius]
  rw [← real_inner_self_eq_norm_sq, he, (primary_mem.mp u.property).1 _ ht.radius,
    real_inner_smul_right,real_inner_self_eq_norm_sq]
  change _ = 2 * (t^d)^2 * d * ‖u.val‖^2
  ring

theorem primary_gram_cross (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : Regular t) (h : i ≠ j) (u v : Primary G Δ d) :
    ⟪raised G Δ ht.radius i u.val,raised G Δ ht.radius j v.val⟫_ℝ =
       2 * (t^d)^2 * ⟪u,J hc hb d h v⟫_ℝ := by
  have he (x : Space G Δ) :
      ⟪raised G Δ ht.radius i u.val,raised G Δ ht.radius j x⟫_ℝ =
        t^d * (-(2 * ⟪(J hc hb d h u).val, flow G Δ t x⟫_ℝ)) := by
    refine (dense_lift G Δ).induction_on
      (p := fun z => ⟪raised G Δ ht.radius i u.val,raised G Δ ht.radius j z⟫_ℝ =
        t^d * (-(2 * ⟪(J hc hb d h u).val,flow G Δ t z⟫_ℝ)))
      x (isClosed_eq (by fun_prop) (by fun_prop)) (fun f => ?_)
    rw [raised_lift hc hb (transverse_bound hc hb) ht,primary_gram_raw hc hb ht,
      ite_eq_right h,zero_mul,zero_mul,zero_sub,← J_test hc hb h u,lift_shrink,
      flow_lift hc hb ht.radius]
  rw [he,(primary_mem.mp v.property).1 _ ht.radius,real_inner_smul_right]
  have hs : ⟪(J hc hb d h u).val,v.val⟫_ℝ = -⟪u,J hc hb d h v⟫_ℝ :=
    J_skew hc hb h u v
  rw [hs]
  ring

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
