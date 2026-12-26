module

public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Value
import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Independent

/-! The disconnected exterior contributes an identical factor to the
numerator and denominator of any Fourier insertion supported inside.
The cut is defined after weakening the radii, as in xy-cft/kelvin/bond.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal

open MeasureTheory PhaseDiagram.XY
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open LayerBridge.Twist (integral_independent)

variable {I E : Type} [DecidableEq I] (g : Graph I E) (q : I → ℝ) (D : Finset I)

def retain (i : I) : ℝ := if i ∈ D then q i else 0

theorem weaken_retain (e : E) : g.weaken (retain q D) e =
    if g.left e ∈ D ∧ g.right e ∈ D then g.weaken q e else 0 := by
  by_cases hl : g.left e ∈ D <;> by_cases hr : g.right e ∈ D <;>
    simp [Graph.weaken, retain, hl, hr]

variable [Fintype E]

theorem weight_depends (z w : I → Circle) (h : ∀ i ∈ D, z i = w i) :
    angleWeight g.charge (g.weaken (retain q D)) 1 z =
      angleWeight g.charge (g.weaken (retain q D)) 1 w := by
  unfold angleWeight
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [weaken_retain]
  split_ifs with he
  · have ha : g.charge e z = g.charge e w := by
      change z (g.left e) / z (g.right e) = w (g.left e) / w (g.right e)
      rw [h _ he.1, h _ he.2]
    rw [ha]
  simp

variable [Fintype I]

theorem weight_split (hh : ∀ e, 0 < g.weaken q e → (g.left e ∈ D ↔ g.right e ∈ D))
    (z : I → Circle) :
    angleWeight g.charge (g.weaken q) 1 z =
      angleWeight g.charge (g.weaken (retain q D)) 1 z *
        angleWeight g.charge (g.weaken (retain q Dᶜ)) 1 z := by
  rw [angleWeight, angleWeight, angleWeight, ← Real.exp_add, ← Finset.sum_add_distrib]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [weaken_retain, weaken_retain]
  rcases (g.weaken_nonneg q e).eq_or_lt with he | he
  · simp [← he]
  by_cases ha : g.left e ∈ D
  · simp [ha, (hh e he).mp ha]
  simp [ha, mt (hh e he).mpr ha]

theorem fourier_retain (hh : ∀ e, 0 < g.weaken q e → (g.left e ∈ D ↔ g.right e ∈ D))
    (x y : I) (hx : x ∈ D) (hy : y ∈ D) :
    fourier g.charge (g.weaken q) (evaluation x / evaluation y) =
      fourier g.charge (g.weaken (retain q D)) (evaluation x / evaluation y) := by
  let W (S : Finset I) := angleWeight g.charge (g.weaken (retain q S)) 1
  let P (z : I → Circle) := re (z x / z y)
  have hc (S : Finset I) : Continuous (W S) := continuous_angleWeight _ _ _
  have hp : Continuous P := continuous_re.comp ((continuous_apply x).div' (continuous_apply y))
  have hd : Disjoint D Dᶜ := disjoint_compl_right
  have hv := integral_independent hd (hc D) (hc Dᶜ) (weight_depends g q D)
    (weight_depends g q Dᶜ)
  have hP (z w : I → Circle) (h : ∀ i ∈ D, z i = w i) : P z * W D z = P w * W D w := by
    unfold P W
    rw [h _ hx, h _ hy, weight_depends g q D z w h]
  have hn := integral_independent hd (hp.mul (hc D)) (hc Dᶜ) hP (weight_depends g q Dᶜ)
  simp only [Pi.mul_apply] at hn
  have hz : 0 < ∫ z, W Dᶜ z ∂product I := PhaseDiagram.XY.partition_pos _ _ _
  unfold fourier coefficient PhaseDiagram.XY.partition
  simp only [weight_split g q D hh, ← mul_assoc]
  change (∫ z, P z * W D z * W Dᶜ z ∂product I) / (∫ z, W D z * W Dᶜ z ∂product I) =
    (∫ z, P z * W D z ∂product I) / (∫ z, W D z ∂product I)
  rw [hn, hv, mul_div_mul_right _ _ hz.ne']

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal
end
