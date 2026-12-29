module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Multiply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Operate

/-! Finite formal products are bounded on a common jet box.
No increase of the algebra order is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Meet.Reading.Orbit.Moment (size size_nonneg)
open LocalTest (blend_term)
open Letter.Period.Mark.Slice (box_down)
open Letter.Period.Local.Control (size_sub)
open Band.Path (amount amount_nonneg amount_term_le size_sum)

variable (v) {p : ℕ}

theorem amount_add (M k : ℕ) (hp : 2 ≤ p) (x y : Test) :
    amount v M k p (x+y) ≤ amount v M k p x + amount v M k p y := by
  rw [amount,amount,amount,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [map_add]
  exact Meet.Reading.Orbit.Insertion.Variation.size_add k hp _ _

theorem amount_sub (M k : ℕ) (hp : 2 ≤ p) (x y : Test) :
    amount v M k p (x-y) ≤ amount v M k p x + amount v M k p y := by
  rw [amount,amount,amount,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [map_sub]
  exact size_sub k hp _ _
theorem blend_amount (M k : ℕ) (hp : 2 ≤ p) :
    ∃ C ≥ (0:ℝ), ∀ x y : Test, amount v M k p (blend x y) ≤
      C * (amount v M (k+1) (2*p) x * amount v M (k+1) (2*p) y) := by
  let D := Jet.box (Fin r) M
  refine ⟨∑ d ∈ D, ∑ _ ∈ antidiagonal d, (4:ℝ)*2^k,
    sum_nonneg (fun _ _ => sum_nonneg fun _ _ => by positivity),fun x y => ?_⟩
  rw [amount,sum_mul]
  refine sum_le_sum fun d hd => ?_
  rw [blend_term,sum_mul]
  refine (size_sum (v := v) _ _ k hp).trans (sum_le_sum fun h hh => ?_)
  have hx : h.1 ∈ D := box_down hd
    ((le_add_of_nonneg_right (show 0 ≤ h.2 from bot_le)).trans_eq (mem_antidiagonal.mp hh))
  have hy : h.2 ∈ D := box_down hd (le_add_self.trans_eq (mem_antidiagonal.mp hh))
  exact (times_size v k hp _ _).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (amount_term_le hx _ _ x) (amount_term_le hy _ _ y)
      (size_nonneg ..) (amount_nonneg ..)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
