module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Lowest

/-! Translation Gram form for a vector of dimension four.
It retains the lowering Gram, since the vector need not be primary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ}
    {q : Fin 3 → Space G Δ}

def Turns (q : Fin 3 → Space G Δ) : Prop :=
  ∀ (a i j : Fin 3) (p : Raw),
    ⟪q a,M₀ G Δ i j p⟫_ℝ = ⟪spinAction q a i j,lift G Δ p⟫_ℝ

theorem turns (h : ∀ (x : Word) (a i j : Fin 3),
    ⟪q a,M G Δ x.label x.point i j⟫_ℝ =
      ⟪spinAction q a i j,state G Δ x.label x.point⟫_ℝ) : Turns q := by
  intro a i j p
  have he (x : Word) : ⟪q a,Word.M G Δ i j x⟫_ℝ =
      ⟪spinAction q a i j,vector G Δ x⟫_ℝ := by
    rw [vector_eq_state]
    exact h x a i j
  rw [M₀,← lin_vector,lin_combine,lin_combine]
  simp only [combine,inner_sum,real_inner_smul_right,he]

theorem gram (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) (hq : ∀ i, Eigen G Δ 4 (q i)) (hm : Turns q)
    (i j a : Fin 3) (y : Space G Δ) :
    ⟪raised G Δ hr.radius i (q a), raised G Δ hr.radius j y⟫_ℝ =
      ⟪lowered G Δ hr.radius j (q a),lowered G Δ hr.radius i y⟫_ℝ +
      r^(4:ℝ) * ((if i = j then 2 else 0) * 4 * ⟪q a,flow G Δ r y⟫_ℝ -
        2 * ⟪spinAction q a i j,flow G Δ r y⟫_ℝ) := by
  have hu := transverse_bound hc hb
  have he : extend (S G Δ r) (q a) = r^(4:ℝ) • q a := hq a r hr.radius
  refine (dense_lift G Δ).induction_on (p := fun z =>
    ⟪raised G Δ hr.radius i (q a), raised G Δ hr.radius j z⟫_ℝ =
      ⟪lowered G Δ hr.radius j (q a),lowered G Δ hr.radius i z⟫_ℝ +
      r^(4:ℝ) * ((if i = j then 2 else 0) * 4 * ⟪q a,flow G Δ r z⟫_ℝ -
        2 * ⟪spinAction q a i j,flow G Δ r z⟫_ℝ))
    y (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [raised_lift hc hb hu hr,lowered_lift hc hb hu hr,gram_first hc hb hu hr,he,
    real_inner_smul_left,real_inner_smul_left,(hq a).weak hc hb,hm,
    flow_lift hc hb hr.radius,← lift_shrink G Δ hr.radius]
  ring

theorem closed_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) (hq : ∀ i, Eigen G Δ 4 (q i)) (hm : Turns q)
    (hl : ∑ i, lowered G Δ hr.radius i (q i) = 0)
    (hcurl : ∀ i j, raised G Δ hr.radius i (q j) = raised G Δ hr.radius j (q i)) :
    ∀ j, q j = 0 := by
  intro j
  let L := lowered G Δ hr.radius
  let R := raised G Δ hr.radius
  let C := (r^(4:ℝ))^2 * ‖q j‖^2
  have hdiag (i : Fin 3) : 8*C ≤ ⟪R i (q j),R i (q j)⟫_ℝ := by
    rw [gram hc hb hr hq hm,hq j _ hr.radius,spinAction,sub_self,inner_zero_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
      ite_eq_left rfl]
    unfold C
    linarith only [sq_nonneg ‖L i (q j)‖]
  have hcross (i : Fin 3) : ⟪R j (q i),R i (q j)⟫_ℝ =
      ⟪L i (q i),L j (q j)⟫_ℝ + (if i = j then 6*C else 0) + 2*C := by
    rw [gram hc hb hr hq hm,hq j _ hr.radius]
    by_cases h : i = j
    · subst i
      simp only [spinAction,ite_true,sub_self,inner_zero_left,
        real_inner_smul_right,real_inner_self_eq_norm_sq,L,C]
      ring
    simp only [spinAction,h,Ne.symm h,ite_false,ite_true,zero_sub,inner_neg_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,L,C]
    ring
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdiag i)
  have he (i) : ⟪R i (q j),R i (q j)⟫_ℝ =
      ⟪L i (q i),L j (q j)⟫_ℝ + (if i = j then 6*C else 0) + 2*C :=
    (congrArg (fun z => ⟪z,R i (q j)⟫_ℝ) (hcurl i j)).trans (hcross i)
  have hz : ∑ i, L i (q i) = 0 := hl
  simp only [he,Finset.sum_add_distrib,← sum_inner,hz,inner_zero_left,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hle
  have hc₀ : C ≤ 0 := by linarith only [hle]
  have hp := sq_pos_of_pos (Real.rpow_pos_of_pos hr.radius.1 4)
  have hnonpos := nonpos_of_mul_nonpos_right hc₀ hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hnonpos.antisymm (sq_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
