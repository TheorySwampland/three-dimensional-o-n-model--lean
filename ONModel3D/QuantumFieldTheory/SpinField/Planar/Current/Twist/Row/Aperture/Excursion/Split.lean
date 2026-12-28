module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Entrance

/-! Read the middle of a path from two ends, stopping at two
different sets. The first entrance changes the table for the second.
A product bound on the still intact target then separates the two
costs of rejoining the original exterior legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I} {A D : I → Prop}

variable {x y : I} {B : I → Prop} {C K : ℝ≥0∞} {U : I → Reading I}

/-- The cost of restoring the path from the marked site and the
leg from the window, with the table at the entrance left free. -/
def price (q : I → ℝ) (x a : I) (D : I → Prop) (U : I → Reading I) :=
  enter G q x D fun j r => leg G x a r * U j r

theorem split (hq : 0 ≤ q) (hx : ¬ D x) (hy : ¬ B y)
    (hd : ∀ i, A i → D i) (hb : ∀ i, A i → B i)
    (hu : ∀ i, Measurable (U i)) (hm : ∀ i, Monotone (U i))
    (hp : price G q x a D U ≤ C)
    (hp' : ∀ j r, Entered G q D j r → price G r y b B U ≤ C)
    (h : ∀ j r, Entered G q D j r → ∀ k s, Entered G r B k s →
      visit G s k j A ≤ K * (U j s * U k s)) :
    read G q x y A (fun r => leg G x a r * leg G y b r) ≤ K * C^2 := by
  have hf : Measurable (fun r => leg G x a r * leg G y b r) :=
    (leg_measurable G x a).mul (leg_measurable G y b)
  rw [read_enter G hf hd,sq,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_right hp (K * C))
  unfold price
  rw [← enter_mul G _ (F := fun j r => leg G x a r * U j r) (fun j => (leg_measurable G x a).mul (hu j))]
  refine enter_le G hq hx fun j r hj => ?_
  rw [read_swap G _ _ _ _ hf,read_enter G hf hb,
    show K*C*(leg G x a r*U j r) = K*(leg G x a r*U j r)*C by ac_rfl]
  refine le_trans ?_ (mul_le_mul_right (hp' j r hj) _)
  unfold price
  rw [← enter_mul G _ (F := fun k s => leg G y b s * U k s) (fun k => (leg_measurable G y b).mul (hu k))]
  refine enter_le G hj.nonnegative hy fun k s hk => ?_
  refine (read_le G hk.nonnegative k j A (C := leg G x a s * leg G y b s)
    (fun _ _ he => mul_le_mul' (leg_mono G he x a) (leg_mono G he y b))).trans ?_
  calc
    _ ≤ leg G x a r * leg G y b s * (K * (U j r * U k s)) :=
      mul_le_mul' (mul_le_mul' (leg_mono G hk.decrease x a) le_rfl)
        ((h j r hj k s hk).trans (mul_le_mul_right (mul_le_mul_left (hm j hk.decrease) _) K))
    _ = _ := by ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
