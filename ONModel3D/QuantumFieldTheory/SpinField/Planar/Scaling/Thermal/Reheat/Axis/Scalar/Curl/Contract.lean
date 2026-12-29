module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Rotation

/-! The contracted lowering of the divergence has energy three.
Its norm is detected by the trace of the original tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open Critical QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ r : ℝ}
    {q : Fin 3 → Space G Δ}

open Stress.Insertion.Radial.Mirror (Internal)

def Covariant (q : Fin 3 → Space G Δ) : Prop :=
  ∀ B : Stress.Tensor, B.transpose * B = 1 →
    ∀ i, spatial G Δ B (q i) = ∑ j, B j i • q j

variable {T : Fin 3 → Fin 3 → Space G Δ}
    {z : Fin 3 → Space G Δ}

private theorem pairing (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) {x : Space G Δ} (hx : Eigen G Δ 3 x) (hl : Lowest x)
    (hs : ∀ B : Stress.Tensor, B.transpose * B = 1 → spatial G Δ B x = x)
    (i j : Fin 3) (y : Space G Δ) :
    ⟪raised G Δ hr.radius i x,raised G Δ hr.radius j y⟫_ℝ =
      (if i = j then 6 * (r^(3:ℝ))^2 else 0) * ⟪x,y⟫_ℝ := by
  let u : Primary G Δ 3 := ⟨x,primary_mem.mpr ⟨hx,hl⟩⟩
  have hm := invariant_test hc hb hx hs
  have hu := transverse_bound hc hb
  refine (dense_lift G Δ).induction_on (p := fun y =>
    ⟪raised G Δ hr.radius i x, raised G Δ hr.radius j y⟫_ℝ =
      (if i = j then 6 * (r^(3:ℝ))^2 else 0) * ⟪x, y⟫_ℝ)
    y (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [raised_lift hc hb hu hr]
  calc
    _ = r^(3:ℝ) * ((if i = j then 2 else 0) * 3 * ⟪x, lift G Δ (shrink Δ hr.radius f)⟫_ℝ -
      2 * ⟪x, M₀ G Δ i j (shrink Δ hr.radius f)⟫_ℝ) :=
      primary_gram_raw hc hb hr i j u (shrink Δ hr.radius f)
    _ = _ := by
      rw [hm, mul_zero, sub_zero, lift_shrink G Δ hr.radius, ← flow_lift hc hb hr.radius,
        ← flow_symm hc hb hr.radius, hx r hr.radius, real_inner_smul_left]
      by_cases h : i = j <;> simp only [h, ite_true, ite_false] <;> ring

private theorem lowered_pair (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hr : Regular r) {x : Space G Δ} (hx : Eigen G Δ 3 x)
    (hl : ∀ i, Lowers i (q i) (z i)) (i : Fin 3) :
    ⟪raised G Δ hr.radius i x,q i⟫_ℝ = r^(3:ℝ) * ⟪x,z i⟫_ℝ := by
  have hpair (v : Space G Δ) :
      ⟪q i,raised G Δ hr.radius i v⟫_ℝ = ⟪z i,flow G Δ r v⟫_ℝ := by
    refine (dense_lift G Δ).induction_on (p := fun v =>
      ⟪q i,raised G Δ hr.radius i v⟫_ℝ = ⟪z i,flow G Δ r v⟫_ℝ)
      v (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
    rw [raised_lift hc hb (transverse_bound hc hb) hr,flow_lift hc hb hr.radius,
      ← lift_shrink G Δ hr.radius,hl i]
  rw [real_inner_comm,hpair,hx _ hr.radius,real_inner_smul_right,real_inner_comm]

theorem contracted_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hgap : ∀ v : Space G Δ, Eigen G Δ 1 v → Internal v → v = 0)
    (hr : Regular r) (hq : ∀ i, Eigen G Δ 4 (q i)) (hi : ∀ i, Internal (q i))
    (hs : Covariant q) (ht : ∑ i, T i i = 0)
    (hd : ∀ j, q j = ∑ i, raised G Δ hr.radius i (T i j))
    (hl : ∀ i, Lowers i (q i) (z i)) : ∑ i, z i = 0 := by
  let x := ∑ i, z i
  have hx : Eigen G Δ 3 x := by
    have he (i) : Eigen G Δ 3 (z i) := by
      simpa only [show (4:ℝ)-1 = 3 by norm_num] using (hl i).eigen hc hb (hq i)
    intro s h
    simp only [x,map_sum,fun i => he i s h,Finset.smul_sum]
  have hix : Internal x := by
    intro a ha
    rw [sum_inner]
    exact Finset.sum_eq_zero fun i _ => (hi i).lowered hc (hl i) a ha
  have hfixed := lowering_sum_fixed hc hs hl
  have hlow := lowest_of_scalar hc hb hgap hx hix hfixed
  have hp (j) : r^(3:ℝ) * ⟪x,z j⟫_ℝ =
      6 * (r^(3:ℝ))^2 * ⟪x,T j j⟫_ℝ := by
    rw [← lowered_pair hc hb hr hx hl,hd j,inner_sum]
    simp only [pairing hc hb hr hx hlow hfixed,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true]
  have he : r^(3:ℝ) * ‖x‖^2 = 0 := by
    calc
      _ = ∑ i, r^(3:ℝ) * ⟪x,z i⟫_ℝ := by
        rw [← Finset.mul_sum,← inner_sum,real_inner_self_eq_norm_sq]
      _ = 0 := by
        rw [Finset.sum_congr rfl (fun i _ => hp i),← Finset.mul_sum,
          ← inner_sum,ht,inner_zero_right,mul_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp he).resolve_left (Real.rpow_pos_of_pos hr.radius.1 _).ne'))

theorem stress_zero (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hgap : ∀ v : Space G Δ, Eigen G Δ 1 v → Internal v → v = 0)
    (hr : Regular r) (hq : ∀ i, Eigen G Δ 4 (q i)) (hi : ∀ i, Internal (q i))
    (hs : Covariant q) (ht : ∑ i, T i i = 0)
    (hd : ∀ j, q j = ∑ i, raised G Δ hr.radius i (T i j))
    (hcurl : ∀ i j, raised G Δ hr.radius i (q j) = raised G Δ hr.radius j (q i)) :
    ∀ j, q j = 0 := by
  choose z _ hl using fun i => band_lowers hc hb (hq i).band i
  have hz := contracted_zero hc hb hgap hr hq hi hs ht hd hl
  have hm := turns (q := q) fun a => rotation_weak hc hs a.label a.good
  refine closed_zero hc hb hr hq hm ?_ hcurl
  have he (i) : lowered G Δ hr.radius i (q i) = r^(4:ℝ) • z i := by
    apply inner_lift_ext
    intro p
    rw [lowered_adjoint hc hb (transverse_bound hc hb) hr,real_inner_smul_left,hl i,
      show extend (S G Δ r) (q i) = r^(4:ℝ) • q i from hq i r hr.radius,real_inner_smul_left]
  simp only [he,← Finset.smul_sum,hz,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
