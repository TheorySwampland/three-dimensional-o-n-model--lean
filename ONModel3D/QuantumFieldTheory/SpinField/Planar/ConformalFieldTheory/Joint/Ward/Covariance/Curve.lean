module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Label.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Ward.Covariance.Special
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Tensor.Global.Generator

/-! # The infinitesimal primary law along the four families of motions

The total variation is linear in the three fields which describe a motion
at the insertions, namely its velocity, its local rotation and its rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ContDiff

open Stress.WardFlux (specialField specialFrame rotateField Motion.turn Motion.J)
open Stress.WardFlux

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {l : Fin n → Label} {x : Config 2 n}

/-- Sum of the primary variations of all insertions with free infinitesimal data. -/
def variation (G : Mixed) (Δ : ℝ) (l : Fin n → Label) (x v : Config 2 n)
    (R : Fin n → Frame 2) (s : Fin n → ℝ) : ℝ :=
  fderiv ℝ (G n l) x v + (∑ i, weight Δ (l i) * s i) * G n l x +
    ∑ i, G n (Function.update l i (CurrentStressKernel.rotate (R i) (l i))) x

/-- A curve of primary motions through the identity has no total variation. -/
theorem variation_curve (hG : IsPolarized G) (hx : Function.Injective x)
    {p : ℝ → Point 2 → Point 2} {Q : ℝ → Point 2 → Frame 2} {s : ℝ → Point 2 → ℝ}
    {V : Point 2 → Point 2} {R : Point 2 → Frame 2} {r : Point 2 → ℝ}
    (p₀ : ∀ u, p 0 u = u) (Q₀ : ∀ u, Q 0 u = 1) (s₀ : ∀ u, s 0 u = 1)
    (hp : ∀ u, HasDerivAt (fun t => p t u) (V u) 0)
    (hQ : ∀ u a b, HasDerivAt (fun t => Q t u a b) (R u a b) 0)
    (hs : ∀ u, HasDerivAt (fun t => s t u) (-r u) 0)
    (hc : ∀ᶠ t in 𝓝 (0:ℝ), G n (fun i => CurrentStressKernel.transform (Q t (x i)) (l i))
      (fun i => p t (x i)) = (∏ i, s t (x i) ^ weight Δ (l i)) * G n l x) :
    variation G Δ l x (fun i => V (x i)) (fun i => R (x i)) (fun i => r (x i)) = 0 := by
  have hm := Slot.moving hG hx (p := fun t i => p t (x i)) (funext fun i => p₀ (x i))
    (hasDerivAt_pi.mpr fun i => hp (x i))
    (q := fun t i => CurrentStressKernel.transform (Q t (x i)) (l i))
    (r := fun i => CurrentStressKernel.rotate (R (x i)) (l i))
    (funext fun i => by simp only [Q₀, transform_one])
    (fun t i => Slot.assemble_transform _ _) (fun i => Slot.assemble_rotate _ _)
    (fun i k => Slot.coordinate_deriv (Q₀ (x i)) (hQ (x i)) (l i) k)
  have hf (i : Fin n) : HasDerivAt (fun t => s t (x i) ^ weight Δ (l i))
      (-(weight Δ (l i) * r (x i))) 0 := by
    refine ((hs (x i)).rpow_const (p := weight Δ (l i)) (.inl (by simp [s₀]))).congr_deriv ?_
    rw [s₀, Real.one_rpow]
    ring
  have hg := (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hf i).mul_const (G n l x)
  simp only [s₀, Real.one_rpow, Finset.prod_const_one, one_smul,
    Finset.sum_neg_distrib] at hg
  have he := hm.unique (hg.congr_of_eventuallyEq hc)
  rw [variation]
  linarith only [he]

theorem variation_translation (hG : IsPolarized G)
    (hc : PrimaryCovariance G (weight Δ) CurrentStressKernel.transform)
    (l : Fin n → Label) (hx : Function.Injective x) (b : Point 2) :
    variation G Δ l x (fun _ => b) (fun _ => 0) (fun _ => 0) = 0 := by
  refine variation_curve hG hx (p := fun t u => u + t • b) (Q := fun _ _ => 1)
    (s := fun _ _ => 1) (V := fun _ => b) (R := fun _ => 0) (r := fun _ => 0)
    (by simp) (fun _ => rfl) (fun _ => rfl) (fun u => ?_)
    (fun _ _ _ => hasDerivAt_const _ _) (fun _ => by
      rw [neg_zero]
      exact hasDerivAt_const _ _) (Eventually.of_forall fun t => ?_)
  · simpa using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add u
  simpa only [Function.comp_def, Matrix.one_mulVec, one_smul, Real.one_rpow,
    Finset.prod_const_one] using
    hc.similarity n l x hx 1 (t • b) 1 (by simp) one_pos

theorem variation_dilation (hG : IsPolarized G)
    (hc : PrimaryCovariance G (weight Δ) CurrentStressKernel.transform)
    (l : Fin n → Label) (hx : Function.Injective x) :
    variation G Δ l x x (fun _ => 0) (fun _ => 1) = 0 := by
  refine variation_curve hG hx (p := fun t u => (1+t) • u) (Q := fun _ _ => 1)
    (s := fun t _ => (1+t)⁻¹) (V := id) (R := fun _ => 0) (r := fun _ => 1)
    (by simp) (fun _ => rfl) (by simp) (fun u => ?_)
    (fun _ _ _ => hasDerivAt_const _ _) (fun _ => ?_) ?_
  · simpa using ((hasDerivAt_id' (0:ℝ)).const_add 1).smul_const u
  · refine (((hasDerivAt_id' (0:ℝ)).const_add 1).inv (by norm_num)).congr_deriv ?_
    norm_num
  filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ) < 0)] with t ht
  have hr : 0 < 1+t := by linarith
  simpa only [Function.comp_def, Matrix.one_mulVec, add_zero, Real.rpow_neg hr.le,
    Real.rpow_sum_of_pos hr, Real.inv_rpow hr.le, Finset.prod_inv_distrib] using
    hc.similarity n l x hx 1 0 (1+t) (by simp) hr

theorem variation_rotation (hG : IsPolarized G)
    (hc : PrimaryCovariance G (weight Δ) CurrentStressKernel.transform)
    (l : Fin n → Label) (hx : Function.Injective x) (j k : Fin 3) :
    variation G Δ l x (fun i => (-Motion.J j k).mulVec (x i)) (fun _ => -Motion.J j k)
      (fun _ => 0) = 0 := by
  refine variation_curve hG hx (p := fun t u => (Motion.turn j k t).transpose.mulVec u)
    (Q := fun t _ => (Motion.turn j k t).transpose) (s := fun _ _ => 1)
    (V := fun u => (-Motion.J j k).mulVec u) (R := fun _ => -Motion.J j k) (r := fun _ => 0)
    (by simp) (by simp) (fun _ => rfl) (fun u => ?_) (fun _ a b => ?_) (fun _ => by
      rw [neg_zero]
      exact hasDerivAt_const _ _) (Eventually.of_forall fun t => ?_)
  · rw [Matrix.neg_mulVec]
    exact Motion.inverse_turn_deriv_point j k u
  · let E : Frame 2 →ₗ[ℝ] ℝ :=
      { toFun := fun M => M a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    open scoped Matrix.Norms.Operator in
    exact E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (Motion.transpose_turn_deriv j k)
  have hQ := mul_eq_one_comm.mp (Motion.turn_orthogonal j k t)
  simpa only [Function.comp_def, one_smul, add_zero, Real.one_rpow, Finset.prod_const_one] using
    hc.similarity n l x hx (Motion.turn j k t).transpose 0 1
      (by rw [Matrix.transpose_transpose]; exact hQ) one_pos

theorem variation_special (hG : IsPolarized G)
    (hc : PrimaryCovariance G (weight Δ) CurrentStressKernel.transform)
    (l : Fin n → Label) (hx : Function.Injective x) (j : Fin 3) :
    variation G Δ l x (fun i => specialField (x i) j) (fun i => specialFrame (x i) j)
      (fun i => 2 * x i j) = 0 := by
  refine variation_curve hG hx (p := Chart.move j) (Q := Chart.rotor j) (s := Chart.den j)
    (V := fun u => specialField u j) (R := fun u => specialFrame u j) (r := fun u => 2 * u j)
    (Chart.move_zero j) (Chart.rotor_zero j) (Chart.den_zero j) (Chart.move_deriv j)
    (Chart.rotor_deriv j) (fun u => ?_) ?_
  · exact (Chart.den_deriv j u).congr_deriv (by ring)
  have hd : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < Chart.den j t (x i) :=
    eventually_all.mpr fun i => Chart.den_eventually j (x i)
  exact hd.mono fun t ht => special_primary hc l hx ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint
end
