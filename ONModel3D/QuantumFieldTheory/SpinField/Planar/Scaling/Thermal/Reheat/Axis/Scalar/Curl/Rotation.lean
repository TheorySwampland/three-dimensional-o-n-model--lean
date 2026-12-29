module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Primary

/-! The infinitesimal rotation of a covariant radial vector and
the orthogonal invariance of its contracted lowering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {q z : Fin 3 → Space G Δ}

theorem rotation_weak (hc : G.IsConformal (fun _ => Δ))
    (hq : ∀ B : Stress.Tensor, B.transpose * B = 1 →
      ∀ a, spatial G Δ B (q a) = ∑ k, B k a • q k)
    {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n} (hy : Good y) (a i j : Fin 3) :
    ⟪q a, M G Δ l y i j⟫_ℝ =
      ⟪(if a = i then q j else 0) - (if a = j then q i else 0), state G Δ l y⟫_ℝ := by
  by_cases hij : i = j
  · subst j
    have ha : angular y i i = 0 := by funext k; simp [angular]
    simp [M, ha]
  let L : Point 2 →L[ℝ] Space G Δ :=
    ∑ k : Fin 3, (ContinuousLinearMap.proj k).smulRight (q k)
  have hL (u : Point 2) : L u = ∑ k, u k • q k := by simp [L]
  have haxis (k : Fin 3) : L (axis k) = q k := by
    simp [hL, axis, Pi.single_apply, ite_smul]
  have hturn (θ : ℝ) :
      ⟪q a, turn G Δ i j θ (state G Δ l y)⟫_ℝ =
        ⟪L (plane i j (-θ) (axis a)), state G Δ l y⟫_ℝ := by
    have hrotate : turn G Δ i j (-θ) (q a) = L (plane i j (-θ) (axis a)) := by
      rw [turn, hq _ (plane_orthogonal hij (-θ)), hL, ← plane_mulVec, axis,
        Matrix.mulVec_single_one]
      rfl
    have he := turn_adjoint hc hij (-θ) (q a) (state G Δ l y)
    rw [hrotate, neg_neg] at he
    exact he.symm
  have hleft := (hasDerivAt_const (0:ℝ) (q a)).inner ℝ (turn_deriv_state hc hij l hy)
  have hplane : HasDerivAt (fun θ : ℝ => plane i j (-θ) (axis a))
      ((axis a) i • axis j - (axis a) j • axis i) 0 := by
    have he := (plane_deriv i j (axis a)).scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
    rwa [neg_smul, one_smul, neg_sub] at he
  have hright := (L.hasFDerivAt.comp_hasDerivAt 0 hplane).inner ℝ
    (hasDerivAt_const (0:ℝ) (state G Δ l y))
  have he := hleft.unique (hright.congr_of_eventuallyEq (Filter.Eventually.of_forall hturn))
  have hcoeff (k m : Fin 3) : L ((axis a : Point 2) k • axis m) = if a = k then q m else 0 := by
    rw [map_smul, haxis]
    simp [axis, Pi.single_apply, eq_comm, ite_smul]
  simpa only [inner_zero_left, inner_zero_right, zero_add, add_zero, map_sub, hcoeff] using he

private theorem spatial_P (hc : G.IsConformal (fun _ => Δ))
    {B : Stress.Tensor} (hB : B.transpose * B = 1)
    {n : ℕ} (l : Fin n → Fin 2) {y : Config 2 n} (hy : Good y) (i : Fin 3) :
    spatial G Δ B (P G Δ l y i) = ∑ j, B j i • P G Δ l (B.mulVec ∘ y) j := by
  have hdir : (fun _ : Fin n => B.mulVec (axis i)) = ∑ j, B j i • translation n j := by
    funext k j
    simp [axis, Matrix.col_apply, Finset.sum_apply, translation,
      Pi.single_apply]
  rw [spatial_translate hc hB l hy, hdir, map_sum]
  simp only [map_smul, P]

private theorem sum_inner_orthogonal {B : Stress.Tensor} (hB : B * B.transpose = 1)
    (u v : Fin 3 → Space G Δ) :
    (∑ i, ⟪∑ j, B j i • u j, ∑ k, B k i • v k⟫_ℝ) = ∑ i, ⟪u i, v i⟫_ℝ := by
  have hcoeff (j k : Fin 3) :
      (∑ i, B j i * B k i) = if j = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
      congrFun (congrFun hB j) k
  calc
    _ = ∑ i, ∑ j, ∑ k, B j i * (B k i * ⟪u j, v k⟫_ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [real_inner_smul_left, inner_sum, real_inner_smul_right]
      exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
    _ = ∑ j, ∑ k, (∑ i, B j i * B k i) * ⟪u j, v k⟫_ℝ := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := by
      simp only [hcoeff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem lowering_sum_fixed (hc : G.IsConformal (fun _ => Δ))
    (hq : ∀ B : Stress.Tensor, B.transpose * B = 1 →
      ∀ i, spatial G Δ B (q i) = ∑ j, B j i • q j)
    (hlow : ∀ i, Lowers i (q i) (z i)) (B : Stress.Tensor) (hB : B.transpose * B = 1) :
    spatial G Δ B (∑ i, z i) = ∑ i, z i := by
  apply inner_vector_ext
  intro a
  have hBB : B * B.transpose = 1 := mul_eq_one_comm.mp hB
  have hBt : B.transpose.transpose * B.transpose = 1 := by
    rw [Matrix.transpose_transpose, hBB]
  let y := B.transpose.mulVec ∘ a.point
  have hy : Good y := a.good.spatial hBt
  have hback : B.mulVec ∘ y = a.point := by
    funext k
    change B.mulVec (B.transpose.mulVec (a.point k)) = a.point k
    rw [Matrix.mulVec_mulVec, hBB, Matrix.one_mulVec]
  have hP (i : Fin 3) :
      spatial G Δ B (P G Δ a.label y i) = ∑ j, B j i • P G Δ a.label a.point j := by
    rw [spatial_P hc hB a.label hy i, hback]
  have hlow_state {w : Config 2 a.length} (hw : Good w) (i : Fin 3) :
      ⟪z i, state G Δ a.label w⟫_ℝ = ⟪q i, P G Δ a.label w i⟫_ℝ := by
    simpa only [vector_eq_state, Word.P, Good.word] using (hlow i).vector (hw.word a.label)
  rw [vector_eq_state]
  calc
    _ = ⟪spatial G Δ B (∑ i, z i), spatial G Δ B (state G Δ a.label y)⟫_ℝ := by
      rw [spatial_state hc hB a.label hy, hback]
    _ = ∑ i, ⟪q i, P G Δ a.label y i⟫_ℝ := by
      simp only [spatial_inner hc hB, sum_inner, hlow_state hy]
    _ = ∑ i, ⟪spatial G Δ B (q i), spatial G Δ B (P G Δ a.label y i)⟫_ℝ := by
      simp only [spatial_inner hc hB]
    _ = ∑ i, ⟪q i, P G Δ a.label a.point i⟫_ℝ := by
      simp only [hq B hB, hP]
      exact sum_inner_orthogonal hBB _ _
    _ = _ := by simp only [sum_inner, hlow_state a.good]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl
end
