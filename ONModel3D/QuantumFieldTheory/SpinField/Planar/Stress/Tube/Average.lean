module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Pair
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.LinearCombination

/-! Averaging one free direction on the second set of pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
  {S T : Finset I} {x y : E → I} {J L : E → ℝ} {K C : ℝ}

/-- Integrate opposite pairs against the Haar probability of a common angle. -/
theorem paired_mass {W : (I → Circle) → ℝ} (hW : Continuous W)
    (h : ∀ z : Circle, joint S T W 1 (fun _ => z) + joint S T W 1 (fun _ => -z) ≤ C) :
    2 * wiredMass S T W (fun _ => ()) 1 ≤ C := by
  let f (a : Unit → Circle) := joint S T W 1 (fun _ => a ())
  let g : Unit → Circle := fun _ => -1
  have hf : Continuous f := (continuous_joint S T hW 1).comp
    (continuous_pi fun _ => continuous_apply ())
  have hg : Continuous (fun a => f (g * a)) := hf.comp (continuous_const.mul continuous_id)
  have ha (a : Unit → Circle) : f a + f (g * a) ≤ C := by
    have he : (g * a) () = -a () := by
      apply Circle.ext
      simp [g]
    unfold f
    rw [he]
    exact h _
  have hi := integral_mono (μ := XY.product Unit)
    ((hf.integrable_of_hasCompactSupport (.of_compactSpace _)).add
      (hg.integrable_of_hasCompactSupport (.of_compactSpace _))) (integrable_const C) ha
  simp only [Pi.add_apply, integral_add (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_mul_left_eq_self f g, integral_const, probReal_univ, one_smul] at hi
  rw [two_mul]
  exact hi

/-- The free-angle excess is at most exponential in the square of the curvature. -/
theorem wired_upper (hd : Disjoint S T) (hL : 0 ≤ L)
    (hp : Hole.Profile (fun z => joint S T (graphWeight x y L) 1 (fun _ => z)) K) (hK : K ≤ C) :
    wired S T (graphWeight x y L) (fun _ => ()) 1 ≤
      Real.exp (2 * C ^ 2) * marginal S (graphWeight x y L) 1 := by
  let W := graphWeight x y L
  let a := fixAngles S (1 : I → Circle) (fun _ => quarter)
  have hs (i : I) (hi : i ∈ S) : a i = 1 := ite_eq_left hi
  have ht (i : I) (hi : i ∈ T) : a i = quarter :=
    ite_eq_right (Finset.disjoint_left.mp hd.symm hi)
  have ho := pinned_opposite x y hL hd a hs ht
  dsimp only at ho
  rw [pinned_graph_const] at ho
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hpos : ∀ z, 0 < W z := graphWeight_pos _ _ _
  have hb := le_of_mul_le_mul_left (paired_mass hw (pair_upper hp hK)) (by norm_num : (0 : ℝ) < 2)
  rw [wired_eq_div, marginal, ← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos T hw hpos 1) (total_pos hw hpos), mul_comm, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hb (total_pos hw hpos).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ho (Real.exp_pos _).le

theorem marginal_product_le (hd : Disjoint S T) (hL : 0 ≤ L) :
    let W := graphWeight x y L
    marginal S W 1 * marginal T W 1 ≤
      wiredMass S T W (fun _ => ()) 1 / ∫ z, W z ∂XY.product I := by
  intro W
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hpos : ∀ z, 0 < W z := graphWeight_pos _ _ _
  refine (mul_le_mul_of_nonneg_right (marginal_le_wired (x := x) (y := y) hd hL)
    (marginal_pos _ hw hpos 1).le).trans_eq ?_
  rw [wired_eq_div, marginal, ← mul_div_assoc, div_mul_cancel₀ _ (pinned_pos T hw hpos 1).ne']

theorem aligned_nonneg (hd : Disjoint S T) (hL : 0 ≤ L) :
    let W := graphWeight x y L
    marginal S W 1 * marginal T W 1 ≤ marginal (S ∪ T) W 1 := by
  intro W
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hpos : ∀ z, 0 < W z := graphWeight_pos _ _ _
  refine (marginal_product_le (x := x) (y := y) hd hL).trans ?_
  apply div_le_div_of_nonneg_right _ (total_pos hw hpos).le
  have hi := ((continuous_joint S T hw 1).comp
    (continuous_comp_index (fun _ => ()))).integrable_of_hasCompactSupport
      (μ := XY.product Unit) (.of_compactSpace _)
  refine (integral_mono hi (integrable_const (pinned (S ∪ T) W 1)) ?_).trans_eq (by simp)
  intro a
  unfold W joint
  rw [graphWeight_eq]
  exact pinned_le _ _ hL _

/-- A bounded cross response forces excess joint mass at the aligned pair. -/
theorem aligned_lower (hd : Disjoint S T) (hL : 0 ≤ L)
    (hp : Hole.Profile (fun z => joint S T (graphWeight x y L) 1 (fun _ => z)) K)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ K) :
    let W := graphWeight x y L
    let P := marginal S W 1 * marginal T W 1
    t * P ≤ (2 + t) * (marginal (S ∪ T) W 1 - P) := by
  intro W P
  let Z := ∫ z, W z ∂XY.product I
  let q := joint S T W 1 (fun _ => quarter) / Z
  have hw : Continuous W := continuous_graphWeight _ _ _
  have hz : 0 < Z := total_pos hw (graphWeight_pos _ _ _)
  have he : joint S T W 1 (fun _ => 1) = pinned (S ∪ T) W 1 := joint_one S T W
  have h₁ : 2 * P ≤ marginal (S ∪ T) W 1 + q := by
    refine (mul_le_mul_of_nonneg_left (marginal_product_le (x := x) (y := y) hd hL)
      zero_le_two).trans ?_
    unfold q marginal
    rw [← mul_div_assoc, ← add_div, ← he]
    exact div_le_div_of_nonneg_right (paired_mass hw (pair_linear hp)) hz.le
  have h₂ : (1 + t) * q ≤ marginal (S ∪ T) W 1 := by
    unfold q marginal
    rw [← mul_div_assoc, ← he]
    exact div_le_div_of_nonneg_right (slope_lower hp ht') hz.le
  linear_combination (1 + t) * h₁ + h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Tube
end
