module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Graph
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Star
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction

/-!
# Passing from two finite fields to two hard pins

Both real integrals have the same Haar normalization. The concentration
of the field on the union of the two sets gives the hard pin ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist MeasureTheory Filter
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {u v : E → V} {J : E → ℝ} {S T : Finset V} {C : ℝ}

/-- A field with constant strength on a set of vertices. -/
def pinField (S : Finset V) (t : ℝ) (x : V) := if x ∈ S then t else 0

private theorem field_projection (S : Finset V) (t : ℝ) (j : Fin (2 : ℕ+))
    (σ : V → Spin 2) :
    LeeYang.projection (N := 2) (pinField S t) j σ = t * ∑ x ∈ S, (σ x).val j := by
  simp only [LeeYang.projection, pinField, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]

omit [Fintype V] [DecidableEq V] in
private theorem first_coord (σ : V → Spin 2) (x : V) :
    XY.re (XY.points V σ x) = (σ x).val 0 :=
  congrFun (congrArg Prod.fst (Critical.Amplitude.coords_points σ)) x

omit [Fintype V] [DecidableEq V] in
private theorem second_coord (σ : V → Spin 2) (x : V) :
    XY.im (XY.points V σ x) = (σ x).val 1 :=
  congrFun (congrArg Prod.snd (Critical.Amplitude.coords_points σ)) x

private theorem star_joint (hd : Disjoint S T) (t : ℝ) (z : V → Circle)
    (j : Fin (2 : ℕ+)) (hs : ∀ x ∈ S, z x = 1)
    (ht : ∀ σ : V → Spin 2, ∀ x ∈ T, XY.re (XY.points V σ x / z x) = (σ x).val j) :
    (∫ w, graphWeight u v J w * LayerBridge.Twist.star (S ∪ T) id t z w ∂XY.product V) =
      jointZ u v J (pinField S t) (pinField T t) j := by
  rw [← (XY.points_preserving V).integral_comp (XY.points V).measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  have hw : graphWeight u v J (XY.points V σ) =
      Real.exp (LayerBridge.Capacity.exchange u v J σ) := by
    simp only [LayerBridge.Capacity.exchange, XY.inner_eq]
    rfl
  have he (x : V) (hx : x ∈ S) : XY.re (XY.points V σ x / z x) = (σ x).val 0 := by
    rw [hs x hx, div_one]
    exact first_coord _ _
  rw [hw, LayerBridge.Twist.star, Finset.sum_union hd]
  simp only [id_eq]
  rw [Finset.sum_congr rfl he, Finset.sum_congr rfl (ht σ),
    ← Real.exp_add, Stiffness.Slab.act, field_projection, field_projection, mul_add, add_assoc]

theorem pinBound_of_cross (hJ : 0 ≤ J) (hd : Disjoint S T)
    (h : ∀ t : ℝ, 0 < t → cross u v J (pinField S t) (pinField T t) ≤ C) :
    PinBound (graphWeight u v J) S T (Real.exp (2 * C)) := by
  intro z hs ht
  have hc := continuous_graphWeight u v J
  have h₁ := tendsto_star (S ∪ T) id 1 hc
  have h₂ := tendsto_star (S ∪ T) id z hc
  apply le_of_tendsto_of_tendsto h₁ (h₂.const_mul (Real.exp (2 * C)))
  filter_upwards [eventually_gt_atTop 0] with t hpos
  rw [star_joint hd t 1 0 (fun _ _ => rfl)
      (fun σ x _ => by rw [Pi.one_apply, div_one]; exact first_coord _ _),
    star_joint hd t z 1 hs
      (fun σ x hx => by rw [ht x hx, re_div_quarter]; exact second_coord _ _),
    ← mul_div_assoc]
  have hp (R : Finset V) : ∀ x, 0 ≤ pinField R t x := by
    intro x
    unfold pinField
    split <;> positivity
  exact div_le_div_of_nonneg_right ((jointZ_le hJ (hp S) (hp T)).trans
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (h t hpos) zero_le_two))
      (jointZ_pos u v J _ _ 1).le)) (scale_pos _ _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
