module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarMoment

/-! # Returning the bond estimates to the planar spin product -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

open MeasureTheory StatisticalMechanics.PhaseDiagram
open scoped InnerProductSpace

variable {V E : Type} [Fintype E] (x y : E → V) (J : E → ℝ)
    (P : (E → Bool) → Prop)

def trial (a : V → ℝ) :=
  ∑ b : E → Bool, if P b then ∏ e, chance (J e) (a (x e)) (a (y e)) (b e) else 0

theorem trial_continuous : Continuous (trial x y J P) := by
  refine continuous_finsetSum _ fun b _ => ?_
  by_cases hb : P b
  · simp only [ite_eq_left hb]
    refine continuous_finsetProd _ fun e _ => ?_
    have hp : Continuous fun a : V → ℝ =>
        1 - Real.exp (-(2 * J e * max (a (x e) * a (y e)) 0)) := by fun_prop
    cases h' : b e
    · exact continuous_const.sub hp
    · exact hp
  · simp only [ite_eq_right hb]
    exact continuous_const

theorem sum_weight_trial (u : V → I) (c : V → Bool) :
    (∑ b, if P b then weight x y J u c b else 0) =
      signWeight x y J u c * trial x y J P (signedCoordinate u c) := by
  rw [trial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [weight, edge, Finset.prod_mul_distrib, signWeight, Real.exp_sum, mul_ite, mul_zero]

theorem trial_restrict {A : Type} [Fintype A] [DecidableEq A] (f : A → E)
    (hf : Function.Injective f) (Q : (A → Bool) → Prop) (a : V → ℝ) :
    trial x y J (fun b => Q (b ∘ f)) a =
      ∑ b, if Q b then ∏ i, chance (J (f i)) (a (x (f i))) (a (y (f i))) (b i) else 0 :=
  fiber_sum (fun e => chance (J e) (a (x e)) (a (y e))) (fun _ => chance_sum _ _ _) f hf Q

variable [Fintype V] [DecidableEq V]

theorem sum_trial (u : V → I) :
    (∑ c : V → Bool, ∑ d : V → Bool,
      planarWeight x y J (signedPair u c d) * trial x y J P (signedPair u c d).1) =
      ∑ c, signPartition x y J (otherBlock u) *
        ∑ b, if P b then weight x y J u c b else 0 := by
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [planarWeight_signed]
  simp only [signedPair, ← Finset.sum_mul, ← Finset.mul_sum, sum_signWeight,
    sum_weight_trial]
  ac_rfl

theorem total_eq :
    total x y J P =
      signCount V * ∫ η, planarWeight x y J (planarCoords η) *
        trial x y J P (planarCoords η).1 ∂spinProduct 2 V := by
  have hw : Continuous (planarWeight x y J) := by unfold planarWeight; fun_prop
  have h := integral_planar_average
    (hw.fun_mul ((trial_continuous x y J P).comp continuous_fst))
  simpa only [Function.comp_apply, sum_trial, total] using h.symm

omit [DecidableEq V] in
theorem trial_coordinate (i : Fin 2) :
    (∫ η, planarWeight x y J (planarCoords η) * trial x y J P (fun j => (η j).val i)
      ∂spinProduct 2 V) =
      ∫ η, planarWeight x y J (planarCoords η) *
        trial x y J P (planarCoords η).1 ∂spinProduct 2 V := by
  let U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i 0)
  let e : (V → Spin 2) ≃ₜ (V → Spin 2) := Homeomorph.piCongrRight fun _ => rotateSpin (N := 2) U
  have hm : MeasurePreserving e (spinProduct 2 V) (spinProduct 2 V) :=
    measurePreserving_pi _ _ (f := fun _ => rotateSpin (N := 2) U)
      (fun _ => rotateSpin_measurePreserving _)
  rw [← hm.integral_comp e.measurableEmbedding (fun η =>
    planarWeight x y J (planarCoords η) * trial x y J P (planarCoords η).1)]
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only
  rw [planarWeight_inner, planarWeight_inner]
  refine congrArg₂ (· * ·) (congrArg Real.exp (Finset.sum_congr rfl fun j _ => ?_))
    (congrArg (trial x y J P) (funext fun j => ?_))
  · exact congrArg (J j * ·) (U.inner_map_map _ _).symm
  · change (η j).val i = (η j).val (Equiv.swap i (0 : Fin 2) 0)
    rw [Equiv.swap_apply_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end
