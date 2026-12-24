module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Pair
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Source
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The curvature of a table which is the difference of a site profile. A local
rotation moves the profile to the field, so the curvature is the sum of the
squared differences of the profile over the transverse kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange Changes current response generator)
open FixedCenter.Large (contact wedge curvature)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ}
  {h : I → ℝ}


/-- The generator of the plane on the products of two spins. -/
theorem generator_inner (hij : i ≠ j) (s t : Spin N) :
    ⟪(generator j i).op s.val, (generator j i).op t.val⟫_ℝ = contact i j s t ∧
      ⟪s.val, (generator j i).op t.val⟫_ℝ = wedge i j s t := by
  have he (x : SpinSpace N) (c : Fin N) := ExternalField.Decay.generator_apply hij.symm x c
  constructor
  · rw [FixedCenter.Large.Charge.Pairing.inner_eq_sum, Finset.sum_eq_add i j hij]
    · simp only [he, ite_true, hij.symm, ite_false, contact]
      ring
    · intro c _ hc
      simp [he, hc.1, hc.2]
    · simp
    · simp
  · rw [FixedCenter.Large.Charge.Pairing.inner_eq_sum, Finset.sum_eq_add i j hij]
    · simp only [he, ite_true, hij.symm, ite_false, wedge]
      ring
    · intro c _ hc
      simp [he, hc.1, hc.2]
    · simp
    · simp

/-- The curvature of the differences of a profile. -/
theorem profile_curvature [DecidableEq I] (hij : i ≠ j) (φ : I → ℝ) :
    2 * curvature u v J i j (act i u v J h) (fun e => φ (v e) - φ (u e)) =
      ∑ x, ∑ y, h x * h y * (φ x - φ y)^2 * kernel i j u v J h x y := by
  let H := act (N := N) i u v J h
  let C := current (N := N) u v J j i φ
  let W := projection (N := N) (fun x => φ x * h x) j
  have hH : Continuous H := continuous_act _ _ _ _ _
  have hC : Continuous C := LayerBridge.Capacity.continuous_current u v J j i φ
  have hW : Continuous W := continuous_projection _ _
  have hD : Continuous fun σ => -C σ + W σ := hC.neg.add hW
  have hd : Changes j i φ H fun σ => -C σ + W σ := fun t σ =>
    (LayerBridge.Capacity.changes_exchange u v J j i φ t σ).add
      (LayerBridge.Capacity.changes_projection hij.symm φ h t σ)
  have h1 := LayerBridge.Capacity.change_mean hH hD hW (continuous_projection _ _).neg hd
    (LayerBridge.Capacity.changes_transverse hij.symm φ fun x => φ x * h x)
  have h2 := LayerBridge.Capacity.change_mean hH hD hC
    (LayerBridge.Capacity.continuous_response u v J j i φ) hd
    (LayerBridge.Capacity.changes_current u v J j i φ)
  have hW0 : mean H W = 0 := by
    have h3 := ExternalField.Decay.mean_combine hH (fun x => φ x * h x) (fun _ => 0)
      (fun x σ => (σ x).val j) (fun x σ => (σ x).val j)
      (fun x => ExternalField.Decay.continuous_coord x j)
      (fun x => ExternalField.Decay.continuous_coord x j)
    simp only [zero_mul, add_zero] at h3
    refine h3.trans (Finset.sum_eq_zero fun x _ => ?_)
    change _ * mean (act i u v J h) _ = 0
    rw [act_eq, ExternalField.Decay.mean_axis (profile_free hij) (fun _ => rfl), mul_zero]
  have hC0 : mean H C = 0 := by
    have h3 := LayerBridge.Capacity.mean_derivative_zero hH hD hd
    have h4 : mean H (fun σ => -C σ + W σ) = mean H (fun σ => -C σ) + mean H W :=
      LayerBridge.Capacity.mean_add H hC.neg hW hH
    rw [h4, LayerBridge.Capacity.mean_neg, hW0, add_zero, neg_eq_zero] at h3
    exact h3
  have hcov (F : (I → Spin N) → ℝ) (hF : Continuous F) (h0 : mean H F = 0) :
      covariance H F (fun σ => -C σ + W σ) = -mean H (fun σ => F σ * C σ) +
        mean H (fun σ => F σ * W σ) := by
    have h4 : mean H (fun σ => -(F σ * C σ) + F σ * W σ) =
        mean H (fun σ => -(F σ * C σ)) + mean H (fun σ => F σ * W σ) :=
      LayerBridge.Capacity.mean_add H (hF.mul hC).neg (hF.mul hW) hH
    rw [covariance, h0, zero_mul, sub_zero, ← LayerBridge.Capacity.mean_neg, ← h4]
    exact congrArg (mean H) (funext fun σ => by ring)
  rw [hcov W hW hW0] at h1
  rw [hcov C hC hC0] at h2
  have hcomm : mean H (fun σ => W σ * C σ) = mean H (fun σ => C σ * W σ) :=
    congrArg (mean H) (funext fun σ => mul_comm _ _)
  have hneg : mean H (-projection (fun x => φ x * (φ x * h x)) i) =
      -mean H (projection (fun x => φ x * (φ x * h x)) i) := LayerBridge.Capacity.mean_neg H _
  rw [hneg] at h1
  have hcurv : curvature u v J i j H (fun e => φ (v e) - φ (u e)) =
      mean H (response u v J j i φ) - mean H (fun σ => C σ * C σ) := by
    refine congrArg₂ (· - ·) (congrArg (mean H) (funext fun σ => ?_))
      (congrArg (mean H) (funext fun σ => ?_))
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [(generator_inner hij _ _).1]
      ring
    · have h3 : FixedCenter.Large.flow u v J i j (fun e => φ (v e) - φ (u e)) σ = -C σ := by
        simp only [C, current, FixedCenter.Large.flow]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [(generator_inner hij _ _).2]
        ring
      rw [h3]
      ring
  have hleg := legCurvature_eq (N := N) (u := u) (v := v) (J := J) (κ := (id : I → I)) (g := h)
    (d := φ) hij
  have ht : legTotal (id : I → I) h = h := by
    funext x
    simp [legTotal, Finset.sum_filter]
  rw [ht] at hleg
  refine Eq.trans ?_ hleg
  congr 1
  rw [legCurvature]
  change curvature u v J i j H _ = _
  rw [hcurv]
  have h3 : mean H (projection (N := N) (fun x => φ x * (φ x * h x)) i) =
      mean H (fun σ => ∑ x, h x * (φ x)^2 * (σ (id x)).val i) :=
    congrArg (mean H) (funext fun σ => Finset.sum_congr rfl fun x _ => by
      simp only [id]
      ring)
  have h4 : mean H (fun σ => W σ * W σ) =
      mean H (fun σ => (∑ x, h x * φ x * (σ (id x)).val j)^2) :=
    congrArg (mean H) (funext fun σ => by
      rw [sq]
      have h5 : W σ = ∑ x, h x * φ x * (σ (id x)).val j :=
        Finset.sum_congr rfl fun x _ => by
          simp only [id]
          ring
      rw [h5])
  change _ = mean H _ - mean H _
  rw [← h3, ← h4]
  linarith only [h1, h2, hcomm]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
