module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Outward.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Use the original reference distance to normalize the exterior leg. At this one fixed direction every choice of the outer marker shares the same bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward

open Critical Finset Real Reference TreeJet WordJet
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Relay.Positive (divisor Estimate)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {β : Group3 →* Equiv.Perm A} {m c j d L s k : ℕ} {K : Channel (width m) A}
    {ν : State} {ε α γ H M Z R D : ℝ} {p : Site} {x : X}
    {w : Expense.Price ν m α} {hc : Meet.Mixing.Interior K}
    {mark : Fin 2 → A → ℝ} {q : Letters A}

local notation "n₀" => 2*c*j
local notation "S₀" => Relay.Layout.domain m (c*j)
local notation "Z₀" => box (Survey.extentBox m (2*c*j))
local notation "D₀" => TreeJet.Layout.outer m (2*c*j) (d/16) p
local notation "r₀" => Arm.test ε k j
local notation "t₀" => (-(j:ℤ))

def Forecast (hc : Meet.Mixing.Interior K) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (x : X) (k : ℕ) (ε R D : ℝ)
    (a : Place m c j d p) : Prop :=
  ∀ i : Fin 2, ∃ f,
    Prediction (table hb S₀ x) k (Arm.test ε k j) ↑D₀ (Entry.sample K _ (a.single hc).within)
      (fun z => Exchange.Lift.read mark (divisor mark U s t₀ x d) i (z ⟨p,a.point⟩))
      f (exp (R*j)) (exp (-D*j)) ∧ ∀ o, testNorm k (Arm.test ε k j) (f o) ≤ exp (3*ε*j)

set_option maxHeartbeats 2200000 in
theorem forecast (a : Place m c j d p) (hb : Baseline U s (-(j:ℤ)))
    (hu : Consistent U s t₀)
    (hs : Expense.Stage w hc β n₀ k L r₀ (exp (-(R+D+10)*((2*c*j:ℕ):ℝ)))
      (table hb Z₀ x))
    (hl : w.Late n₀ Z) (hm : Expense.Marked β mark)
    (hz : 1 ≤ Z) (hZ : ∀ i z, |mark i z| ≤ Z)
    (hg : Growth ν γ H) (hM : 1 ≤ M)
    (he : Estimate ν mark q U s t₀ x k j L d ε M)
    (hε : α * (2*c:ℕ) = ε)
    (hA : 2*(w.C*Expense.Record.factor m 1*M) ≤ exp (ε*j))
    (hr : Expense.exponent H M (2*Z) m ≤ R)
    (hR : 3*ε ≤ R) (hD : 0 ≤ R+D) :
    Forecast hc mark hb x k ε R D a := by
  have hp := raw a hg hM hz hs.level he hr
  have hq := scaled a w hM he hε hA
  have he' := precision a.multiplier hD hz (apply_nonneg ..) hp
  intro i
  exact source a hb hu hs hl hm (zero_le_one.trans hz) hZ (exp_pos _).le hp hq
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg _))) he' i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Outward
end
