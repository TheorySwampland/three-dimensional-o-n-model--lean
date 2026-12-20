module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Enlarge
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Star
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Restriction

/-! A finite star coupling to the common angles of disjoint marked sets,
os/vector/bridge.md, lines 54–59, and ising-ii/prism/joint.md, lines 79–97. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I E K : Type}

def starCharge (T : Finset I) (r : I → K) (q : E → XY.Charge I) :
    E ⊕ ↥T → XY.Charge (I ⊕ K) :=
  Sum.elim (fun e => liftCharge K (q e))
    (fun i => XY.evaluation (.inl i.val) / XY.evaluation (.inr (r i.val)))

def starCoupling (T : Finset I) (A : E → ℝ) (t : ℝ) : E ⊕ ↥T → ℝ :=
  Sum.elim A (fun _ => t)

variable [Fintype E]

theorem angleWeight_star (T : Finset I) (r : I → K) (q : E → XY.Charge I) (A : E → ℝ)
    (t : ℝ) (a : K → Circle) (z : I → Circle) :
    XY.angleWeight (starCharge T r q) (starCoupling T A t) 1 (Sum.elim z a) =
      XY.angleWeight q A 1 z * star T r t a z := by
  simp only [XY.angleWeight, Fintype.sum_sum_type, Pi.one_apply, mul_one, star,
    ← Real.exp_add, Finset.mul_sum]
  rw [← Finset.sum_coe_sort T]
  rfl

variable [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K] {S T : Finset I}

theorem pinned_star (hd : Disjoint S T) (r : I → K) (q : E → XY.Charge I) (A : E → ℝ)
    (t : ℝ) (v : I → Circle) :
    pinned (enlarge K S) (XY.angleWeight (starCharge T r q) (starCoupling T A t) 1)
      (Sum.elim v 1) =
      ∫ a, ∫ z, XY.angleWeight q A 1 (fixAngles S v z) * star T r t a z
        ∂XY.product I ∂XY.product K := by
  have he (a : K → Circle) (z : I → Circle) : star T r t a (fixAngles S v z) = star T r t a z :=
    star_congr T r t a _ _ fun i hi => ite_eq_right (fun hs => Finset.disjoint_left.mp hd hs hi)
  rw [pinned_sum S (XY.continuous_angleWeight _ _ _)]
  simp only [angleWeight_star, he]

theorem pinned_star_zero (hd : Disjoint S T) (r : I → K) (q : E → XY.Charge I)
    (A : E → ℝ) (v : I → Circle) :
    pinned (enlarge K S) (XY.angleWeight (starCharge T r q) (starCoupling T A 0) 1)
      (Sum.elim v 1) = pinned S (XY.angleWeight q A 1) v := by
  rw [pinned_star hd]
  simp only [star, zero_mul, Real.exp_zero, mul_one, integral_const, probReal_univ, one_smul, pinned]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
