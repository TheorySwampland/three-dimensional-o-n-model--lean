module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Wave
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Test
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Aligned

/-!
# Conditional real characters for a positive interaction

Fix any angle table on the observed set. Every real character has
conditional mean, in absolute value, bounded by its mean at the
all-aligned table. A positive longitudinal field fits the same model.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge MeasureTheory
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles cut phases conditional)

variable {V E : Type} {W : Reading V}

def Supported (S : Finset V) (F : Reading V) : Prop :=
  ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w

inductive Ferro : Reading V → Prop
  | charges {E : Type} [Fintype E] (q : E → XY.Charge V) {J : E → ℝ} (hJ : 0 ≤ J) :
      Ferro (XY.angleWeight q J 1)

namespace Ferro

theorem continuous (h : Ferro W) : Continuous W := by
  cases h
  exact XY.continuous_angleWeight _ _ _

theorem pos (h : Ferro W) (z : Angles V) : 0 < W z := by
  cases h
  exact Real.exp_pos _

theorem even (h : Ferro W) : EvenReading W := by
  cases h
  intro z
  simp [XY.angleWeight, XY.re]

theorem graph [Fintype E] (x y : E → V) {J : E → ℝ} (hJ : 0 ≤ J) :
    Ferro (Twist.graphWeight x y J) := by
  rw [Twist.graphWeight_eq]
  exact .charges _ hJ

theorem mul {B : Reading V} (h : Ferro W) (hb : Ferro B) : Ferro (W * B) := by
  cases h with
  | @charges E _ q J hJ =>
    cases hb with
    | @charges I _ p K hK =>
      have hn : 0 ≤ Sum.elim J K := by
        rintro (e | i)
        · exact hJ e
        · exact hK i
      have he : XY.angleWeight q J 1 * XY.angleWeight p K 1 =
          XY.angleWeight (Sum.elim q p) (Sum.elim J K) 1 := by
        funext z
        simp [XY.angleWeight, Fintype.sum_sum_type, Real.exp_add]
      rw [he]
      exact .charges _ hn

variable [Fintype V] [DecidableEq V]

private theorem conditional_test [Fintype E] (Q : E → XY.Charge V) (J : E → ℝ)
    (S : Finset V) (a : Angles V) (q : XY.Charge V) (u : Circle) :
    conditional S (XY.angleWeight Q J 1) (XY.realTest q u) a =
      XY.angleAverage (fun e => cut S (Q e)) J (phases S Q a)
        (XY.realTest (cut S q) (q (fixAngles S a 1) * u)) := by
  rw [conditional, Twist.pinned_eq_partition]
  have hw (z) : XY.angleWeight Q J 1 (fixAngles S a z) =
      XY.angleWeight (fun e => cut S (Q e)) J (phases S Q a) z := by
    simp only [XY.angleWeight, Pi.one_apply, mul_one]
    apply congrArg Real.exp
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Twist.charge_fixAngles]
    rfl
  have ht (z) : XY.realTest q u (fixAngles S a z) =
      XY.realTest (cut S q) (q (fixAngles S a 1) * u) z := by
    change XY.re (q (fixAngles S a z) * u) = _
    rw [Twist.charge_fixAngles, mul_assoc]
    rfl
  simp only [pinned, XY.angleAverage, hw, ht]

theorem conditional_max (h : Ferro W) (S : Finset V) (a : Angles V) (q : XY.Charge V)
    (u : Circle) :
    conditional S W (XY.realTest q u) a ≤ conditional S W (XY.realTest q 1) 1 := by
  cases h with
  | @charges E _ Q J hJ =>
    have he : fixAngles S 1 1 = (1 : Angles V) := by funext i; simp [fixAngles]
    rw [conditional_test, conditional_test, Twist.phases_one, he, map_one, one_mul]
    exact XY.comparison _ hJ (fun _ => le_rfl) _ _ _

def peak (W : Reading V) (S : Finset V) (q : XY.Charge V) : ℝ :=
  pinned S (fun z => XY.re (q z) * W z) 1 / pinned S W 1

theorem pinned_abs (h : Ferro W) (S : Finset V) (a : Angles V) (q : XY.Charge V) :
    |pinned S (fun z => XY.re (q z) * W z) a| ≤ peak W S q * pinned S W a := by
  have hp := Twist.pinned_pos S h.continuous h.pos a
  rw [← div_le_iff₀ hp, ← abs_of_pos hp, ← abs_div]
  apply abs_le'.mpr
  have h₁ (z) : XY.realTest q 1 z = XY.re (q z) := by simp [XY.realTest]
  have h₂ (z) : XY.realTest q (-1) z = -XY.re (q z) := by simp [XY.realTest, XY.re]
  constructor
  · simpa only [conditional, h₁, peak] using h.conditional_max S a q 1
  · simpa only [conditional, h₁, h₂, peak, pinned, neg_mul, integral_neg, neg_div]
      using h.conditional_max S a q (-1)

end Ferro

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
