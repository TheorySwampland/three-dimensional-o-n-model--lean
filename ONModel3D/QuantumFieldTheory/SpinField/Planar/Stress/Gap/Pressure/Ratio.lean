module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Definition

/-!
# Aligned pressure bounds on the interface

For each interface configuration the conditional pin probability
is maximal at the all-aligned configuration. Subtracting the unpinned
law gives a one-sided bound on the signed excess.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge MeasureTheory
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles joint given marginal)

variable {V : Type} [Fintype V] [DecidableEq V] {S T O : Finset V}
    {W A B : Reading V} {k ε : ℝ}

theorem pinned_normalized (T : Finset V) (W : Reading V) (a : Angles V) :
    pinned T (normalized W) a = pinned T W a / mass W := by
  simp only [normalized, pinned, integral_div]

theorem pinned_pinLaw (S T : Finset V) (W : Reading V) (a : Angles V) :
    pinned T (pinLaw S W) a = joint S T W 1 a / pinned S W 1 := by
  simp only [pinLaw, pinned, joint, Twist.fixAngles_union, integral_div]

namespace Ferro

theorem pinLaw_le (h : Ferro W) (hd : Disjoint S T) (hc : Aligned W S T k) (a : Angles V) :
    pinned T (pinLaw S W) a ≤ k * pinned T (normalized W) a := by
  have hm : given S T W 1 a ≤ given S T W 1 1 := by
    cases h
    exact Twist.given_max hd _ (by assumption) 1 a
  have hh : given S T W 1 1 ≤ k * marginal S W 1 := by
    rw [given, Twist.joint_one, marginal, ← mul_div_assoc,
      div_le_div_iff₀ (Twist.pinned_pos _ h.continuous h.pos _) (Twist.total_pos h.continuous h.pos)]
    exact hc
  have he := hm.trans hh
  rw [given, marginal, ← mul_div_assoc,
    div_le_div_iff₀ (Twist.pinned_pos _ h.continuous h.pos _) (Twist.total_pos h.continuous h.pos)] at he
  rw [pinned_pinLaw, pinned_normalized, ← mul_div_assoc,
    div_le_div_iff₀ (Twist.pinned_pos _ h.continuous h.pos _) h.mass_pos, mul_right_comm k]
  exact he

theorem excessLaw_le (h : Ferro W) (hd : Disjoint S T) (hc : Aligned W S T (1+ε))
    (a : Angles V) :
    pinned T (excessLaw S W) a ≤ ε * pinned T (normalized W) a := by
  have he := h.pinLaw_le hd hc a
  have hi {F : Reading V} (hf : Continuous F) :
      Integrable (fun z => F (fixAngles T a z)) (XY.product V) :=
    (hf.comp ((Twist.continuous_fixAngles T).comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh : pinned T (excessLaw S W) a = pinned T (pinLaw S W) a - pinned T (normalized W) a :=
    integral_sub (hi (continuous_pinLaw S h.continuous)) (hi (continuous_normalized h.continuous))
  rw [hh, sub_le_iff_le_add, add_comm, ← one_add_mul]
  exact he

theorem excess_join_le (hA : Ferro A) (hB : Ferro B) (he : 0 ≤ ε)
    (hS : Disjoint S T) (hO : Disjoint O T)
    (ha : Aligned A S T (1+ε)) (hb : Aligned B O T k) :
    join T (excessLaw S A) (pinLaw O B) ≤ ε * k * join T (normalized A) (normalized B) := by
  have hc := continuous_excessLaw S hA.continuous
  have hd := continuous_pinLaw O hB.continuous
  have hx := continuous_normalized hA.continuous
  have hy := continuous_normalized hB.continuous
  rw [join_eq_pinned T hc hd, join_eq_pinned T hx hy, ← integral_const_mul]
  have hi {F : Reading V} (hf : Continuous F) : Integrable F (XY.product V) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine integral_mono (hi ((Twist.continuous_pinned _ hc).mul (Twist.continuous_pinned _ hd)))
    ((hi ((Twist.continuous_pinned _ hx).mul (Twist.continuous_pinned _ hy))).const_mul _) ?_
  intro a
  dsimp only
  rw [mul_mul_mul_comm ε k]
  exact mul_le_mul (hA.excessLaw_le hS ha _) (hB.pinLaw_le hO hb _)
    (Twist.pinned_pos _ hd (hB.pinLaw_pos _) _).le
    (mul_nonneg he (Twist.pinned_pos _ hx (fun _ => div_pos (hA.pos _) hA.mass_pos) _).le)

end Ferro

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
