module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Primary

/-! Infinitesimal rotation of the weak lowering of a spatial scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial
open scoped Topology InnerProductSpace

theorem rotation_of_lowering {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {x : Space G Δ} {q : Fin 3 → Space G Δ}
    (hc : G.IsConformal (fun _ => Δ))
    (hs : ∀ B : Stress.Tensor, B.transpose * B = 1 → spatial G Δ B x = x)
    (hl : ∀ i, Lowers i x (q i)) {n : ℕ} (l : Fin n → Fin 2) {z : Config 2 n} (hz : Good z)
    (a i j : Fin 3) :
    ⟪q a, M G Δ l z i j⟫_ℝ =
      ⟪(if a = i then q j else 0) - (if a = j then q i else 0), state G Δ l z⟫_ℝ := by
  by_cases hij : i = j
  · subst j
    have ha : angular z i i = 0 := by
      funext u
      simp [angular]
    simp [M, ha]
  let L : Point 2 →L[ℝ] Space G Δ := ∑ k : Fin 3, (ContinuousLinearMap.proj k).smulRight (q k)
  have hL (v : Point 2) : L v = ∑ k, v k • q k := by
    simp [L]
  have haxis (k : Fin 3) : L (axis k) = q k := by
    simp [hL, axis, Pi.single_apply, ite_smul]
  have hpair {w : Config 2 n} (hw : Good w) (k : Fin 3) :
      ⟪q k, state G Δ l w⟫_ℝ = ⟪x, P G Δ l w k⟫_ℝ := by
    simpa only [vector_eq_state, Word.P, Good.word] using (hl k).vector (hw.word l)
  have hread (v : Point 2) :
      ⟪x, fderiv ℝ (state G Δ l) z (fun _ => v)⟫_ℝ = ⟪L v, state G Δ l z⟫_ℝ := by
    have he : (fun _ : Fin n => v) = ∑ k, v k • translation n k := by
      funext u k
      simp [Finset.sum_apply, translation, axis, Pi.single_apply]
    rw [he, map_sum, inner_sum, hL, sum_inner]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, hpair hz, P]
  have hturn (θ : ℝ) :
      ⟪q a, state G Δ l (plane i j θ ∘ z)⟫_ℝ =
        ⟪L (plane i j (-θ) (axis a)), state G Δ l z⟫_ℝ := by
    let R := planeFrame i j θ
    let T := planeFrame i j (-θ)
    have hR : R.transpose * R = 1 := plane_orthogonal hij θ
    have hT : T.transpose * T = 1 := plane_orthogonal hij (-θ)
    have hplane : plane i j θ ∘ z = R.mulVec ∘ z := by
      funext u
      exact (plane_mulVec i j θ (z u)).symm
    have hcomp : T.mulVec ∘ (R.mulVec ∘ z) = z := by
      funext u
      change T.mulVec (R.mulVec (z u)) = z u
      rw [Matrix.mulVec_mulVec, show T = R.transpose from (plane_transpose i j θ).symm,
        hR, Matrix.one_mulVec]
    have hp := spatial_translate hc hT l (hz.spatial hR) a
    rw [hcomp] at hp
    rw [hplane, hpair (hz.spatial hR)]
    calc
      _ = ⟪spatial G Δ T x, spatial G Δ T (P G Δ l (R.mulVec ∘ z) a)⟫_ℝ :=
        (spatial_inner hc hT _ _).symm
      _ = ⟪L (plane i j (-θ) (axis a)), state G Δ l z⟫_ℝ := by
        rw [hs T hT, hp, hread, show T.mulVec (axis a) = _ from plane_mulVec i j (-θ) _]
  have hzero : plane i j 0 ∘ z = z := by
    funext u
    exact plane_zero i j (z u)
  have hdState : HasFDerivAt (state G Δ l) (fderiv ℝ (state G Δ l) z) (plane i j 0 ∘ z) :=
    hzero.symm ▸ state_deriv hc l hz
  have hdLeft := (hasDerivAt_const (0 : ℝ) (q a)).inner ℝ
    (hdState.comp_hasDerivAt 0 (rotation_deriv i j z))
  have hdPlane : HasDerivAt (fun θ : ℝ => plane i j (-θ) (axis a))
      ((axis a) i • axis j - (axis a) j • axis i) 0 := by
    have he := (plane_deriv i j (axis a)).scomp_of_eq 0 (hasDerivAt_id' (0 : ℝ)).neg (by simp)
    rwa [neg_smul, one_smul, neg_sub] at he
  have hdRight := (L.hasFDerivAt.comp_hasDerivAt 0 hdPlane).inner ℝ
    (hasDerivAt_const (0 : ℝ) (state G Δ l z))
  have he := hdLeft.unique (hdRight.congr_of_eventuallyEq (Filter.Eventually.of_forall hturn))
  have hcomponent (k : Fin 3) : (axis a : Point 2) k = if a = k then 1 else 0 := by
    simp [axis, Pi.single_apply, eq_comm]
  have hcoeff (k m : Fin 3) :
      L ((axis a : Point 2) k • axis m) = (if a = k then q m else 0) := by
    rw [map_smul, haxis, hcomponent]
    split <;> simp
  simpa only [M, inner_zero_left, inner_zero_right, zero_add, add_zero,
    map_sub, hcoeff] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
