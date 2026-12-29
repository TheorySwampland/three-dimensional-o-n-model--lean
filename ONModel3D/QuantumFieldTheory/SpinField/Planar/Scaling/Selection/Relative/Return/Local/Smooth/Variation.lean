module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Variation.Slot
import Mathlib.Tactic.Positivity

/-! A mixed finite difference acts on the indicated factors of the
actual joint reading. Each hit raises just that factor's energy floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Meet.Restart.Layer (shiftMap)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Band.Path (amount amount_mono amount_nonneg)
open Finset Module
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous

variable (v) in
def differenced : List (Axis q) → (Fin q → Test) → Fin q → Test
  | [], f => f
  | a :: w, f => vary v a (differenced w f)

def hits : List (Axis q) → Fin q → ℕ
  | [], _ => 0
  | a :: w, i => hits w i + if i = a.1 then 1 else 0

theorem sum_hits (w : List (Axis q)) : ∑ i, hits w i = w.length := by
  induction w with
  | nil => simp [hits]
  | cons a w ih => simp [hits, sum_add_distrib, ih]

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M

theorem difference_joint (L : Dual ℝ B) (w : List (Axis q)) (f : Fin q → Test) (z : Mesh q) :
    Grid.difference w (fun x => L (Product.joint a M f (sites x))) z =
      L (Product.joint a M (differenced v w f) (sites z)) := by
  induction w generalizing z with
  | nil => rfl
  | cons b w ih =>
    change fwdDiff (1 • Grid.axis b)
      (Grid.difference w (fun x => L (Product.joint a M f (sites x)))) z = _
    simp only [one_smul, fwdDiff]
    rw [ih, ih, ← map_sub,
      joint_axis, differenced]

theorem differenced_above {T : ℝ} (V : Band.Spectrum s T) (w : List (Axis q)) (γ : Fin q → ℝ)
    (f : Fin q → Test) (h : ∀ i, V.Above a M (γ i) (f i)) (i : Fin q) :
    V.Above a M (γ i + hits w i) (differenced v w f i) := by
  induction w with
  | nil => simpa only [hits, differenced, Nat.cast_zero, add_zero] using h i
  | cons b w ih =>
    rw [hits, differenced, vary]
    by_cases hi : i = b.1
    · subst i
      simpa only [Function.update_self, ite_true, Nat.cast_add, Nat.cast_one, add_assoc] using
        ih.increment (Pi.single b.2 1)
    · simpa only [Function.update_of_ne hi, hi, ite_false, add_zero] using ih

variable (v) in
private theorem increment_amount (M k p : ℕ) (hp : 2 ≤ p)
    (l : Fin 3) (x : Test) :
    amount v M k p (increment v (Pi.single l 1) x) ≤
      (4 * 2^k * 3^(k+1) + 1) * amount v M (k+1) p x := by
  have hs := Product.shift_amount v M k hp (Pi.single l 1) x
  have he : ‖(Pi.single l 1 : Site)‖ = 1 := by
    simp only [Pi.norm_single, Int.norm_eq_abs, Int.cast_one, abs_one]
  rw [he, show (1:ℝ)+2 = 3 by norm_num] at hs
  rw [increment, LinearMap.sub_apply, one_apply_eq_self, add_mul, one_mul]
  exact (Product.amount_sub v M k hp _ _).trans
    (add_le_add hs (amount_mono hp le_rfl (Nat.le_succ _) x))

variable (v) in
theorem differenced_amount (M k p : ℕ) (hp : 2 ≤ p)
    (w : List (Axis q)) :
    ∃ l : ℕ, ∃ C ≥ (0:ℝ), ∀ (f : Fin q → Test) (i : Fin q),
      amount v M k p (differenced v w f i) ≤ C * amount v M l p (f i) := by
  induction w generalizing k with
  | nil => exact ⟨k,1,zero_le_one,fun _ _ => by rw [differenced, one_mul]⟩
  | cons b w ih =>
    obtain ⟨l,C,hC,h⟩ := ih (k+1)
    let D : ℝ := 4 * 2^k * 3^(k+1) + 1
    have hD : 1 ≤ D := le_add_of_nonneg_left (by positivity)
    have hz : 0 ≤ D := zero_le_one.trans hD
    refine ⟨l,D*C,mul_nonneg hz hC,fun f i => ?_⟩
    rw [differenced, vary, mul_assoc]
    apply le_trans ?_ (mul_le_mul_of_nonneg_left (h f i) hz)
    by_cases hi : i = b.1
    · subst i
      rw [Function.update_self]
      exact increment_amount v M k p hp b.2 _
    · rw [Function.update_of_ne hi]
      exact (amount_mono hp le_rfl (Nat.le_succ _) _).trans
        (le_mul_of_one_le_left (amount_nonneg ..) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
