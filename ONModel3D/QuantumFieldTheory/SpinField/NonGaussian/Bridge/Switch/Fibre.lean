module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Regroup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Radius.Result
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! In the residual graph each bond contributes the two radii of its
endpoints. The powers on the exposed endpoints are inserted separately.
All series below are dominated by the unmodified coefficient product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram XY

variable {I E : Type}

private theorem ends_mem (ends : List I) (p : I → ℝ) (h : 0 ≤ p ∧ p ≤ 1) :
    0 ≤ (ends.map p).prod ∧ (ends.map p).prod ≤ 1 := by
  induction ends with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons x xs ih =>
    rw [List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg (h.1 x) ih.1,(mul_le_of_le_one_right (h.1 x) ih.2).trans (h.2 x)⟩

private theorem edges_mem (l : List (I × I)) (p : I → ℝ) (h : 0 ≤ p ∧ p ≤ 1) :
    let v := (l.map fun e => p e.1 * p e.2).prod
    0 ≤ v ∧ v ≤ 1 := by
  induction l with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons e l ih =>
    have hp := mul_nonneg (h.1 e.1) (h.1 e.2)
    have hq : p e.1 * p e.2 ≤ 1 := (mul_le_of_le_one_right (h.1 e.1) (h.2 e.2)).trans (h.2 e.1)
    exact ⟨mul_nonneg hp ih.1,(mul_le_of_le_one_right hp ih.2).trans hq⟩

private theorem continuous_ends (ends : List I) :
    Continuous fun p : I → ℝ => (ends.map p).prod := by
  induction ends with
  | nil => exact continuous_const
  | cons x xs ih => exact (continuous_apply x).mul ih

private theorem continuous_edges (l : List (I × I)) :
    Continuous fun p : I → ℝ => (l.map fun e => p e.1 * p e.2).prod := by
  induction l with
  | nil => exact continuous_const
  | cons e l ih => exact ((continuous_apply e.1).mul (continuous_apply e.2)).mul ih

def scaled (g : Graph I E) (J : E → ℝ) (p : I → ℝ) (e : E) : ℝ :=
  J e * (p (g.left e) * p (g.right e))

variable [Fintype E] (g : Graph I E) (J : E → ℝ)

theorem layer_scaled (p : I → ℝ) (F : List (I × I) → ℝ) (n : ℕ) (l : List (I × I)) :
    layer g J (fun w => (w.map (fun e => p e.1 * p e.2)).prod * F w) n l =
    (l.map (fun e => p e.1 * p e.2)).prod * layer g (scaled g J p) F n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [layer,layer,Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih,List.map_cons,List.prod_cons,scaled]
    dsimp only
    ac_rfl

theorem continuous_layer {F : List (I × I) → (I → ℝ) → ℝ} (hF : ∀ r, Continuous (F r))
    (n : ℕ) (l : List (I × I)) :
    Continuous fun p => layer g J (fun r => F r p) n l := by
  induction n generalizing l with
  | zero => exact hF l
  | succ n ih => exact continuous_finsetSum _ fun e _ => continuous_const.mul (ih _)

variable [Fintype I]

theorem continuous_scaled_coefficient (A : Charge I) :
    Continuous fun p => coefficient g.charge (scaled g J p) A := by
  simp only [← Current.insertion_generating,Current.generating]
  refine (Current.insertion A).continuous.comp (NormedSpace.exp_continuous.comp ?_)
  refine continuous_finsetSum _ fun i _ => ?_
  have hi : Continuous (fun p : I → ℝ => Current.rate (scaled g J p) i) :=
    (continuous_const.mul ((continuous_apply (g.left i.1)).mul
      (continuous_apply (g.right i.1)))).div_const 2
  exact hi.smul continuous_const

variable [DecidableEq I] (y : I) (d : List (I × I))

theorem integrable_radius {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    Integrable f (Radius.law y d) := by
  have hm : ∀ᵐ p ∂Radius.law y d, p ∈ Set.Icc 0 1 := Radius.support y d
  have hi := (hf.continuousOn.integrableOn_compact (μ := Radius.law y d)
    (isCompact_Icc (a := (0 : I → ℝ)) (b := 1))).integrable
  rwa [Measure.restrict_eq_self_of_ae_mem hm] at hi

theorem integral_layer {F : List (I × I) → (I → ℝ) → ℝ} (hF : ∀ r, Continuous (F r))
    (n : ℕ) (l : List (I × I)) :
    (∫ p, layer g J (fun r => F r p) n l ∂Radius.law y d) =
      layer g J (fun r => ∫ p, F r p ∂Radius.law y d) n l := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    simp only [layer]
    rw [integral_finsetSum _ (fun e _ =>
      (integrable_radius y d (continuous_layer g J hF n ((g.left e,g.right e)::l))).const_mul _)]
    simp only [integral_const_mul,ih]

theorem integral_product_series (hJ : ∀ e, 0 ≤ J e) (A B : Charge I) (ends : List I) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * layer g J
      (fun r => Loop.factor y d r ends * (orient r (A * B) * orient r (B / A))) n [])
      (∫ p, (ends.map p).prod * (coefficient g.charge (scaled g J p) A *
        coefficient g.charge (scaled g J p) B) ∂Radius.law y d) := by
  let F := fun r : List (I × I) => orient r (A * B) * orient r (B / A)
  let G := fun (r : List (I × I)) (p : I → ℝ) =>
    ((ends.map p).prod * (r.map (fun e => p e.1 * p e.2)).prod) * F r
  have hc (r) : Continuous (G r) :=
    ((continuous_ends ends).mul (continuous_edges r)).mul continuous_const
  let q := fun (n : ℕ) (p : I → ℝ) =>
    (n.factorial : ℝ)⁻¹ * layer g J (fun r => G r p) n []
  let b := fun n : ℕ => (n.factorial : ℝ)⁻¹ * layer g J F n []
  have hsum : Summable b := (hasSum_coefficient_product g J hJ A B).summable
  have hbound (n) : ∀ᵐ p ∂Radius.law y d, ‖q n p‖ ≤ b n := by
    filter_upwards [Radius.support y d] with p hp
    have h₀ (r) : 0 ≤ F r := mul_nonneg (orient_nonneg _ _) (orient_nonneg _ _)
    have h₁ (r) := mul_nonneg (ends_mem ends p hp).1 (edges_mem r p hp).1
    have hg (r) : 0 ≤ G r p := mul_nonneg (h₁ r) (h₀ r)
    rw [Real.norm_of_nonneg (show 0 ≤ q n p from
      mul_nonneg (by positivity) (layer_nonneg g hJ hg n []))]
    refine mul_le_mul_of_nonneg_left (layer_mono g hJ (fun r => ?_) n []) (by positivity)
    exact mul_le_of_le_one_left (h₀ r)
      ((mul_le_of_le_one_right (ends_mem ends p hp).1 (edges_mem r p hp).2).trans
        (ends_mem ends p hp).2)
  let f := fun p => (ends.map p).prod * (coefficient g.charge (scaled g J p) A *
    coefficient g.charge (scaled g J p) B)
  have hlim : ∀ᵐ p ∂Radius.law y d, HasSum (fun n => q n p) (f p) := by
    filter_upwards [Radius.support y d] with p hp
    have hJp (e) : 0 ≤ scaled g J p e :=
      mul_nonneg (hJ e) (mul_nonneg (hp.1 _) (hp.1 _))
    have hs := (hasSum_coefficient_product g _ hJp A B).mul_left (ends.map p).prod
    have he (r) : G r p = (ends.map p).prod * ((r.map (fun e => p e.1 * p e.2)).prod * F r) :=
      mul_assoc _ _ _
    simp only [q,he,layer_const_mul,layer_scaled,List.map_nil,List.prod_nil,one_mul,
      mul_left_comm _ (ends.map p).prod]
    exact hs
  have ht := hasSum_integral_of_dominated_convergence (F := q) (fun n _ => b n)
    (fun n => (continuous_const.mul (continuous_layer g J hc n [])).aestronglyMeasurable)
    hbound (Eventually.of_forall fun _ => hsum) (integrable_const _) hlim
  simp only [q,integral_const_mul,integral_layer g J y d hc,G,integral_mul_const,
    Radius.moment] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch
end
