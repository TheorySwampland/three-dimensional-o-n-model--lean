module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Pin
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Independent

/-! Read two disjoint sets of angles jointly, then integrate out the
second set, os/vector/bridge.md, lines 50–61, and ising-ii/prism/joint.md,
lines 79–97. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open MeasureTheory PhaseDiagram

variable {I : Type} [Fintype I] [DecidableEq I] {S T : Finset I}
  {W F : (I → Circle) → ℝ}

omit [Fintype I] in
theorem fixAngles_union (S T : Finset I) (a b z : I → Circle) :
    fixAngles S a (fixAngles T b z) = fixAngles (S ∪ T) (fixAngles S a b) z := by
  funext i
  by_cases hi : i ∈ S <;> simp [fixAngles, hi]

omit [Fintype I] in
theorem fixAngles_comm (hd : Disjoint S T) (a b z : I → Circle) :
    fixAngles T b (fixAngles S a z) = fixAngles S a (fixAngles T b z) := by
  funext i
  by_cases hi : i ∈ S
  · simp [fixAngles, hi, Finset.disjoint_left.mp hd hi]
  · simp [fixAngles, hi]

theorem pinned_twice (hd : Disjoint S T) (_hW : Continuous W) (a b : I → Circle) :
    pinned S (fun z => W (fixAngles T b z)) a = pinned (S ∪ T) W (fixAngles S a b) := by
  simp only [pinned, fixAngles_comm hd, fixAngles_union]

theorem pinned_integral_mul (hd : Disjoint S T) (hW : Continuous W) (hF : Continuous F)
    (hdep : ∀ z w, (∀ i ∈ T, z i = w i) → F z = F w) (a : I → Circle) :
    pinned S (fun z => F z * W z) a =
      ∫ b, F b * pinned (S ∪ T) W (fixAngles S a b) ∂XY.product I := by
  have he (z : I → Circle) : F (fixAngles S a z) = F z :=
    hdep _ _ fun i hi => ite_eq_right (Finset.disjoint_left.mp hd.symm hi)
  have hc : Continuous (fun z => W (fixAngles S a z)) :=
    continuous_curry a (hW.comp (continuous_fixAngles S))
  simpa only [pinned, he, fixAngles_union] using (integral_pinned T hc hF hdep).symm

theorem pinned_integral (hd : Disjoint S T) (hW : Continuous W) (a : I → Circle) :
    pinned S W a = ∫ b, pinned (S ∪ T) W (fixAngles S a b) ∂XY.product I := by
  simpa only [one_mul] using pinned_integral_mul hd hW (continuous_const (y := (1 : ℝ)))
    (fun _ _ _ => rfl) a

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
