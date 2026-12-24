module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Current
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Variation
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import all ONModel3D.StatisticalMechanics.ExternalField.Decay.Rotation

/-! The curvature of the gradient of a site function in a field. The local
rotation by this function moves the angles from the edges to the field, so
only the two-point function of the transverse axis remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large (contact wedge cost flow curvature)
open Slab (act act_eq kernel kernel_ward profile profile_free continuous_act mean_double)
open LayerBridge.Capacity (Changes variation current response changes_current continuous_current
  continuous_response mean_neg mean_add mean_sub hasDerivAt_turn_coord generator)
open ExternalField.Decay (continuous_coord current_eq generator_apply mean_combine torque
  changes_graphAction continuous_torque continuous_graphAction)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {h φ : I → ℝ}


/-- The differences of a site function along the edges. -/
def gradient (u v : E → I) (φ : I → ℝ) (e : E) : ℝ := φ (v e) - φ (u e)

omit [Fintype I] in
theorem flow_gradient (hij : i ≠ j) (φ : I → ℝ) (σ : I → Spin N) :
    flow u v J i j (gradient u v φ) σ = -current u v J j i φ σ := by
  rw [current_eq hij.symm, flow, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [gradient, wedge]
  ring

omit [Fintype I] in
theorem cost_gradient (hij : i ≠ j) (φ : I → ℝ) (σ : I → Spin N) :
    cost u v J i j (gradient u v φ) σ = response u v J j i φ σ := by
  have hi (x y : SpinSpace N) : ⟪x, y⟫_ℝ = ∑ k, x k * y k := by simp [PiLp.inner_apply, mul_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hc : ⟪(generator j i).op (σ (u e)).val, (generator j i).op (σ (v e)).val⟫_ℝ =
      contact i j (σ (u e)) (σ (v e)) := by
    rw [hi, Finset.sum_eq_add_of_mem i j (Finset.mem_univ _) (Finset.mem_univ _) hij]
    · simp only [generator_apply hij.symm, ite_true, ite_eq_right hij.symm, contact]
      ring
    · intro k _ hk
      rw [generator_apply hij.symm, ite_eq_right hk.1, ite_eq_right hk.2, zero_mul]
  rw [hc]
  simp only [gradient]
  ring

/-- The curvature of a gradient, read from the field. -/
theorem curvature_gradient (hij : i ≠ j) (φ : I → ℝ) :
    curvature u v J i j (act (N := N) i u v J h) (gradient u v φ) =
      ∑ x, h x * φ x ^ 2 * mean (act i u v J h) (fun σ => (σ x).val i) -
        ∑ x, ∑ y, h x * φ x * (h y * φ y) * kernel i j u v J h x y := by
  have hH := continuous_act (N := N) i u v J h
  let P (σ : I → Spin N) : ℝ := ∑ x, h x * φ x * (σ x).val j
  let Q (σ : I → Spin N) : ℝ := ∑ x, h x * φ x ^ 2 * (σ x).val i
  have hP : Continuous P := continuous_finsetSum _ fun x _ => (continuous_coord x j).const_mul _
  have hQ : Continuous Q := continuous_finsetSum _ fun x _ => (continuous_coord x i).const_mul _
  have hC := continuous_current (N := N) u v J j i φ
  have hR := continuous_response (N := N) u v J j i φ
  let D (σ : I → Spin N) := -current u v J j i φ σ + P σ
  have hD : Continuous D := hC.neg.add hP
  have hd : Changes j i φ (act i u v J h) D := by
    have h1 := changes_graphAction (u := u) (v := v) (J := J) (f := φ) (A := 0) hij.symm
      (profile_free (h := h) hij) (fun _ => rfl)
    rw [← act_eq] at h1
    refine fun t σ => (h1 t σ).congr_deriv ?_
    refine congrArg (fun r : ℝ => -current u v J j i φ (LayerBridge.Capacity.turn j i φ t σ) + r)
      (Finset.sum_congr rfl fun x _ => ?_)
    simp only [profile, ite_true, Pi.zero_apply, mul_zero, zero_mul, sub_zero]
    ring
  have hp : Changes j i φ P fun σ => -Q σ := by
    intro t σ
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun x (_ : x ∈ Finset.univ) =>
      (hasDerivAt_turn_coord j i j φ t σ x).const_mul (h x * φ x)
    refine h1.congr_deriv ?_
    change _ = -∑ x, h x * φ x ^ 2 * (LayerBridge.Capacity.turn j i φ t σ x).val i
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [generator_apply hij.symm, ite_eq_right hij.symm, ite_eq_left rfl]
    ring
  have v1 := variation hH hD hC hR hd (changes_current u v J j i φ)
  have v2 := variation (G := fun σ => -Q σ) hH hD hP hQ.neg hd hp
  have hCC : Continuous fun σ : I → Spin N => current u v J j i φ σ ^ 2 := hC.pow 2
  have hCP : Continuous fun σ : I → Spin N => current u v J j i φ σ * P σ := hC.mul hP
  have hPP : Continuous fun σ : I → Spin N => P σ ^ 2 := hP.pow 2
  have e1 : mean (act i u v J h) (fun σ => current u v J j i φ σ * D σ) =
      mean (act i u v J h) (fun σ => current u v J j i φ σ * P σ) -
        mean (act i u v J h) (fun σ => current u v J j i φ σ ^ 2) := by
    rw [← mean_sub _ hCP hCC hH]
    exact congrArg _ (funext fun σ => by simp only [D]; ring)
  have e2 : mean (act i u v J h) (fun σ => P σ * D σ) =
      mean (act i u v J h) (fun σ => P σ ^ 2) -
        mean (act i u v J h) (fun σ => current u v J j i φ σ * P σ) := by
    rw [← mean_sub _ hPP hCP hH]
    exact congrArg _ (funext fun σ => by simp only [D]; ring)
  have e3 : mean (act i u v J h) Q =
      ∑ x, h x * φ x ^ 2 * mean (act i u v J h) (fun σ => (σ x).val i) := by
    have h1 := mean_combine hH (fun x => h x * φ x ^ 2) (fun _ => 0) (fun x σ => (σ x).val i)
      (fun x σ => (σ x).val i) (fun x => continuous_coord x i) (fun x => continuous_coord x i)
    simp only [zero_mul, add_zero] at h1
    exact h1
  have e4 : mean (act i u v J h) (fun σ => P σ ^ 2) =
      ∑ x, ∑ y, h x * φ x * (h y * φ y) * kernel i j u v J h x y := by
    refine Eq.trans (congrArg _ (funext fun σ => ?_)) (mean_double hH
      (F := fun x y σ => (σ x).val j * (σ y).val j)
      (fun x y => (continuous_coord x j).mul (continuous_coord y j))
      fun x y => h x * φ x * (h y * φ y))
    simp only [P, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e1] at v1
  rw [e2, mean_neg] at v2
  have h1 : (cost u v J i j (gradient u v φ) : (I → Spin N) → ℝ) = response u v J j i φ :=
    funext (cost_gradient hij φ)
  have h2 : (fun σ : I → Spin N => flow u v J i j (gradient u v φ) σ ^ 2) =
      fun σ => current u v J j i φ σ ^ 2 :=
    funext fun σ => by rw [flow_gradient hij, neg_sq]
  rw [curvature, h1, h2, ← e3, ← e4]
  linarith only [v1, v2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
