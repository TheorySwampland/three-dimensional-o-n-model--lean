module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Likelihood
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exchanging the two recorded coordinates

Conjugation reverses every transverse sign together. Division of the
quarter turn by the angle exchanges the two coordinates. Both operations
preserve the ambient free graph law, with the corresponding relabeling
of the bond table in the second case.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge MeasureTheory Filter
open LayerBridge.Twist (graphWeight quarter coe_quarter)

variable {V E : Type}

/-- Exchange the real and imaginary coordinates of all spins. -/
def turn (a : V → Circle) : V → Circle := (fun _ => quarter) / a

theorem continuous_turn : Continuous (turn (V := V)) :=
  continuous_const.div' continuous_id

theorem coord_turn (i : Fin 2) (z : Circle) :
    coord i (quarter / z) = coord (Equiv.swap 0 1 i) z := by
  fin_cases i <;>
    simp [coord, XY.re, XY.im, div_eq_mul_inv, coe_quarter]

variable [Fintype E] (x y : E → V) (J : E → ℝ)

theorem weight_div (b : Circle) (a : V → Circle) :
    graphWeight x y J ((fun _ => b) / a) = graphWeight x y J a := by
  have he (z w : Circle) : XY.re (b / z / (b / w)) = XY.re (z / w) := by
    rw [div_div_div_cancel_left, XY.real_div, XY.real_div, mul_comm (XY.re w), mul_comm (XY.im w)]
  simp only [graphWeight, Pi.div_apply, he]

theorem average_div [Fintype V] (b : Circle) (F : (V → Circle) → ℝ) :
    Twist.average (graphWeight x y J) (fun a => F ((fun _ => b) / a)) =
      Twist.average (graphWeight x y J) F := by
  have he := integral_div_left_eq_self (fun a => F a * graphWeight x y J a)
    (XY.product V) (fun _ => b)
  simp only [weight_div] at he
  rw [Twist.average, Twist.average, he]

theorem average_inv [Fintype V] (F : (V → Circle) → ℝ) :
    Twist.average (graphWeight x y J) (fun a => F a⁻¹) = Twist.average (graphWeight x y J) F := by
  have he := average_div x y J 1 F
  rw [show (fun _ : V => (1 : Circle)) = 1 from rfl] at he
  simpa only [one_div] using he

variable {A Ω : Finset Site} {s L : ℕ} {ω : BondState A}

def swap (ω : BondState A) : BondState A := fun i => ω (Equiv.swap 0 1 i)

theorem swap_vertical (ω : BondState A) : swap ω 1 = ω 0 := by simp [swap]

theorem twoCrossings_swap (ω : BondState A) :
    TwoCrossings s L (swap ω) 1 ↔ TwoCrossings s L ω 0 := by
  simp only [TwoCrossings, Arm.connected, swap_vertical]

theorem kernel_inverse (o : ↥Ω) (ha : A ⊆ Ω) (ω : BondState A) (a : ↥Ω → Circle) :
    sample Ω (Arm.kernel ω) a⁻¹ = sample Ω (Arm.kernel ω) a := by
  rw [sample_kernel o ha, sample_kernel o ha]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun e _ => ?_
  fin_cases i <;> simp [value, coord, XY.re, XY.im]

theorem kernel_turn (o : ↥Ω) (ha : A ⊆ Ω) (ω : BondState A) (a : ↥Ω → Circle) :
    sample Ω (Arm.kernel ω) (turn a) = sample Ω (Arm.kernel (swap ω)) a := by
  rw [sample_kernel o ha, sample_kernel o ha]
  refine Fintype.prod_equiv (Equiv.swap 0 1) _ _ fun i => ?_
  simp only [value, turn, Pi.div_apply, coord_turn, swap, Equiv.swap_apply_self]

/-- An even test obtained by adding the conjugate reading. -/
def even (F : (V → Circle) → ℝ) (a : V → Circle) : ℝ := F a + F a⁻¹

theorem average_even (o : ↥Ω) (ha : A ⊆ Ω) (ω : BondState A)
    {F : (↥Ω → Circle) → ℝ} (hF : Continuous F) (D : Finset Site) :
    Twist.average (induced NonGaussian.betaChi o D) (even F * sample Ω (Arm.kernel ω)) =
      2 * Twist.average (induced NonGaussian.betaChi o D) (F * sample Ω (Arm.kernel ω)) := by
  let G := F * sample Ω (Arm.kernel ω)
  let W := induced NonGaussian.betaChi o D
  have hc : Continuous G := hF.mul (continuous_sample (Arm.continuous_kernel ω))
  have hw : Continuous W := LayerBridge.Twist.continuous_graphWeight _ _ _
  have he : even F * sample Ω (Arm.kernel ω) = fun a => G a + G a⁻¹ := by
    funext a
    simp only [G, Pi.mul_apply, even, add_mul, kernel_inverse o ha]
  have hi : Twist.average W (fun a => G a⁻¹) = Twist.average W G :=
    average_inv _ _ _ G
  rw [he]
  change Twist.average W (fun a => G a + G a⁻¹) = 2 * Twist.average W G
  have h1 : Integrable (fun a => G a * W a) (XY.product ↥Ω) :=
    (hc.mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Integrable (fun a => G a⁻¹ * W a) (XY.product ↥Ω) :=
    ((hc.comp continuous_inv).mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [two_mul]
  conv_rhs => rhs; rw [← hi]
  simp only [Twist.average, add_mul]
  rw [integral_add h1 h2, add_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
