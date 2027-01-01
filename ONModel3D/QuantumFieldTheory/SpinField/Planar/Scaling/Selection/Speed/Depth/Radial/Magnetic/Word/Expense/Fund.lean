module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Denominator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Census
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same reference pair pays for forecasts at the original site and at each displaced endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

set_option maxHeartbeats 1400000

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox thickness shell Index Sensed axis)
open Layout (budget diameter smallBox outer)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j k n L : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark}
    {Q : Model (↥(box (extentBox m j)) → A)}
    {ν : State} {ε X Z H M U C₀ : ℝ} {v : Price ν m ε}
    {β : Group3 →* Equiv.Perm A} {mark : Fin 2 → A → ℝ}
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "B" => budget m 1
local notation "S" => box (extentBox m j)
namespace Record
variable (h : Record K g j w) (i : Index w)
local notation "a" => w.get i
local notation "d" => diameter (aperture m g) a
local notation "D" => (Prod.fst (Prod.snd (w.get i)) : ℕ)
local notation "r" => axis D

def factor (m g : ℕ) := 256 * (width m:ℝ) * ((g:ℝ)+1)

include h in
theorem comparison (v : Price ν m ε)
    (hH : 0 ≤ H) (ht : v.C * factor m g * C₀ ≤ X)
    (hs : leg ν (D*width L) ≤ C₀*H*leg ν L) :
    leg ν (d*width L) ≤ X*H*leg ν L := by
  have h₁ : 1 ≤ d*width L := Nat.mul_pos (by have := (h.room i).minimum; omega) (width_pos _)
  have h₂ : d*width L ≤ D*width L := Nat.mul_le_mul_right _ (by have := h.small i; omega)
  have h₃ : ((D*width L:ℕ):ℝ) ≤ factor m g * ((d*width L:ℕ):ℝ) := by
    rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h.lower i) (Nat.cast_nonneg _)
  have hc := v.growth.constant_pos
  have hb : 0 ≤ v.C * factor m g := by unfold factor; positivity
  refine (Expense.compare v.growth h₁ h₂ h₃).trans ?_
  refine (mul_le_mul_of_nonneg_left hs hb).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hH)
    (leg_pos v.growth.free _).le

structure Fund (h : Record K g j w) (i : Index w) (β : Group3 →* Equiv.Perm A)
    (mark : Fin 2 → A → ℝ) (Q : Model (↥(box (extentBox m j)) → A))
    (k n : ℕ) (M X Z H : ℝ) : Prop where
  large : 8 ≤ X
  coarse : 1 ≤ Z
  positive : 0 < H
  marker : 1 ≤ M
  upper : ∀ i x, |mark i x| ≤ M
  paid : M ≤ Z * H
  supply : ∀ {p : Site} (u : Position m j (diameter (aperture m g) (w.get i)) p),
    ∃ f : Fin 2 → Report A m j (diameter (aperture m g) (w.get i)) p → Direction,
      Forecast u h.interior β Q k 1 (loss Z n) (pointKernel A ⟨p,u.point⟩)
        (fun i x => C (mark i x)) f (X^4*H) 1

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]

theorem fund
    (ht : v.Late j M) (hM : 1 ≤ M) (hm : ∀ i x, |mark i x| ≤ M) (hf : Marked β mark)
    (h₀ : 1 ≤ C₀) (h₁ : 8 ≤ exp (ε*j)) (h₂ : v.C * factor m g * C₀ ≤ exp (ε*j))
    (hA : Stage v h.interior β j k L (Arm.test ε k j)
      (exp (-(precision ε (exponent v.C C₀ M m) n+10)*j)) Q)
    (hs : leg ν (D*width L) ≤ C₀*H*leg ν L) :
    Fund h i β mark Q k n M (exp (ε*j)) (exp (exponent v.C C₀ M m*j)) H := by
  have hp := inverse_bound v.growth (zero_le_one.trans h₀) (zero_le_one.trans hM)
    (by have := h.large'; omega) hA.level (h.distance i) (h.upper i) hs
  have hH := pos_of_mul_pos_right ((zero_lt_one.trans_le hM).trans_le hp) (exp_pos _).le
  have he := exponent_nonneg v.growth.constant_pos.le (zero_le_one.trans h₀)
    (zero_le_one.trans hM) m
  refine ⟨h₁,one_le_exp_iff.mpr (mul_nonneg he (Nat.cast_nonneg _)),hH,hM,hm,hp,?_⟩
  intro p u
  exact hA.refined ht hf hM hm u (h.comparison i v hH.le h₂ hs)

end Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
