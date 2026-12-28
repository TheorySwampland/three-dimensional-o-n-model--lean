module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Motion

/-! Weak spatial rotation law for the translation charge and the magnetic
gradient. Only the rotation of the second stress index survives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace WardFlux

open QFTInfra.CFT Insertion.Radial Motion

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    {n : ℕ} {x : Config 2 n} {u : Point 2}

def rotateField (j k : Fin 3) (z : Point 2) := -((J j k).mulVec z)

private def rotateLinear (j k : Fin 3) : Point 2 →L[ℝ] Point 2 :=
  LinearMap.toContinuousLinearMap {
    toFun := rotateField j k
    map_add' := fun _ _ => by simp [rotateField, Matrix.mulVec_add, add_comm]
    map_smul' := fun _ _ => by simp [rotateField, Matrix.mulVec_smul]
  }

theorem rotate_smooth (j k : Fin 3) : ContDiff ℝ ∞ (rotateField j k) :=
  (rotateLinear j k).contDiff

theorem jac_rotate (j k : Fin 3) (z : Point 2) (a b : Fin 3) :
    jac (rotateField j k) z a b = (-J j k) a b := by
  let D : Point 2 →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp (rotateLinear j k)
  change fderiv ℝ D z (axis b) = _
  rw [D.fderiv]
  change -(J j k).mulVec (axis b) a = _
  simp only [axis, Matrix.mulVec_single_one, Matrix.neg_apply]
  rfl

private theorem rotate_sum (C : Fin 3 → Column) (j k b a : Fin 3) (u : Point 2) :
    (∑ t, jac (rotateField j k) u t b * C t a u) =
      (if b = j then 1 else 0) * C k a u - (if b = k then 1 else 0) * C j a u := by
  have he (t : Fin 3) : jac (rotateField j k) u t b * C t a u =
      (if t = k then (if b = j then 1 else 0) * C t a u else 0) -
      (if t = j then (if b = k then 1 else 0) * C t a u else 0) := by
    rw [jac_rotate, J, Matrix.neg_apply, Matrix.sub_apply,
      Matrix.single_apply, Matrix.single_apply]
    split_ifs <;> first | ring1 | grind
  simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem observed_rotation (hg : G.IsConformal (fun _ => Δ)) (hx : Good x)
    (hu : u ∈ transition) (i : Fin 2) (l : Fin n → Fin 2) (a b j k : Fin 3) :
    observed hg i b (M G Δ l x j k) a u =
      transport (rotateField j k) (physical G Δ i l x b) a u +
        ((if b = j then 1 else 0) * physical G Δ i l x k a u -
          (if b = k then 1 else 0) * physical G Δ i l x j a u) := by
  have hr (s t : Fin 3) : (-J j k) s t = -(-J j k) t s := by
    have h : J j k s t = -J j k t s :=
      congrArg (fun A : Tensor => A t s) (J_transpose j k)
    rw [Matrix.neg_apply, Matrix.neg_apply, h]
  have hv (s t : Fin 3) : jac (rotateField j k) u s t =
      (-J j k) s t + if s = t then 0 else 0 := by simp only [jac_rotate, ite_self, add_zero]
  have hc := transport_identity hg hx hu i l a b (rotateField j k) (-J j k) 0 hr hv
  rw [rotate_sum, mul_zero, zero_mul, add_zero, neg_mul, mul_neg, neg_sub_neg] at hc
  change ⟪jointState hg i (Matrix.single a b 1) u,
    fderiv ℝ (state G Δ l) x (Insertion.Radial.angular x j k)⟫_ℝ = _
  rw [jointState_derivative hg i _ hu l hx, rotation_correlator hg hx
    (transition_inside hu).1 (transition_inside hu).2]
  rw [rotateField, map_neg] at hc
  exact hc

theorem charge_rotation (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b j k : Fin 3) :
    ⟪chargeState hg i b, M G Δ l x j k⟫_ℝ =
      (if b = j then ⟪chargeState hg i k, state G Δ l x⟫_ℝ else 0) -
      (if b = k then ⟪chargeState hg i j, state G Δ l x⟫_ℝ else 0) := by
  let C := physical G Δ i l x
  let V (d s : Fin 3) : Column := fun a u => (if b = d then 1 else 0) * C s a u
  have hV (d s : Fin 3) : Admissible (V d s) :=
    (physical_regular hg i l hx s).admissible.scale continuous_const
  have he (d s : Fin 3) : flux (V d s) =
      if b = d then ⟪chargeState hg i s, state G Δ l x⟫_ℝ else 0 := by
    unfold V C
    rw [flux_const, flux_physical hg i l hx s]
    split <;> simp
  rw [← flux_observed, ← he j k, ← he k j, ← flux_sub (hV j k) (hV k j)]
  exact flux_of_transport (rotate_smooth j k) (physical_regular hg i l hx b)
    (physical_closed hg i l hx b) (observed_admissible _ _ _ _)
    ((hV j k).sub (hV k j)) (fun a _ h => observed_rotation hg hx h i l a b j k)

theorem gradient_rotation (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b j k : Fin 3) :
    ⟪magneticGradient hg i b, M G Δ l x j k⟫_ℝ =
      (if b = j then ⟪magneticGradient hg i k, state G Δ l x⟫_ℝ else 0) -
      (if b = k then ⟪magneticGradient hg i j, state G Δ l x⟫_ℝ else 0) := by
  rw [M, magneticGradient_derivative hg i b l hx,
    magneticGradient_inner hg i l k hx, magneticGradient_inner hg i l j hx]
  exact rotation_magnet_derivative hg hx i l b j k

theorem residual_rotation (hg : G.IsConformal (fun _ => Δ)) (i : Fin 2)
    (l : Fin n → Fin 2) (hx : Good x) (b j k : Fin 3) :
    ⟪residualState hg i b, M G Δ l x j k⟫_ℝ =
      ⟪(if b = j then residualState hg i k else 0) -
        (if b = k then residualState hg i j else 0), state G Δ l x⟫_ℝ := by
  simp only [residualState, inner_sub_left, charge_rotation hg i l hx,
    gradient_rotation hg i l hx]
  split_ifs <;> simp only [inner_sub_left, inner_zero_left] <;> ring

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
