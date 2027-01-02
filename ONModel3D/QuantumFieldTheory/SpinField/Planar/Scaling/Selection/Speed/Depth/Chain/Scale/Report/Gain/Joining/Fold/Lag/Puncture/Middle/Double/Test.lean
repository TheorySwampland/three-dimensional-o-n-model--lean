module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Double.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Double.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Radius
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pair both predictions against the same arbitrary guarded charge. The single comparison controls every coefficient through the fixed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double

open Critical Filter Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Survey (Index thickness)
open Relay.Layout (Placed domain)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j C r d : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {a : Signal.Mark} {σ W : ℝ} {z c : Site}
    {i : Index p}
local notation "J₀" => C*j
local notation "b₀" => (width m:ℝ)
local notation "A₀" => reduced (σ+1) W a
local notation "D₀" => Prod.fst (Prod.snd A₀)
local notation "zone₀" => (StatisticalMechanics.move c (box r) : Set Site)

open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg_pos)
open Relay.Positive (Estimate divisor cash)
open PowerSeries
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {x : X}
    {ν : State} {s k L : ℕ} {ε θ δ γ ξ M Z H : ℝ} {w : Expense.Price ν m ε}
    {mark : Fin 2 → A → ℝ}
local notation "Λ" => Equator.Window.Ramp.Budget.Plan.Scale.leg ν

variable {S : Finset Site} {I J : Type} [Fintype I] [Fintype J]
    {Q : Model (↥S → A)} {P : Kernel (↥S → A) I} {T : Kernel (↥S → A) J}
    {F G : (↥S → A) → Direction} {f : I → Direction} {v : J → Direction}
    {D : ℕ} {R : ℝ} {W₁ W₂ : Set Site}

def tolerance (D C : ℕ) (R H θ : ℝ) := D + 2*R*C + H + θ + 1

theorem loss (hj : 1 ≤ j) (D C : ℕ) (R H θ : ℝ) :
    let b := exp (R*((C*j:ℕ):ℝ))
    let η := exp (-tolerance D C R H θ*j)*b
    exp (θ*j) * ((η*b+b*η) * exp (H*j)) ≤ exp (-(D:ℝ)*j) := by
  intro b η
  have h₂ : (2:ℝ) ≤ exp j :=
    (show (2:ℝ) ≤ j+1 by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hj]).trans
      (Real.add_one_le_exp _)
  rw [show exp (θ*j) * ((η*b+b*η) * exp (H*j)) =
      2*(exp (θ*j)*η*b*exp (H*j)) by ring]
  unfold η b
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
  simp only [← Real.exp_add,Nat.cast_mul]
  congr 1
  unfold tolerance
  ring

local notation "r₀" => Arm.test θ k j
local notation "b₁" => exp (R*((C*j:ℕ):ℝ))
local notation "η₀" => exp (-tolerance D C R H θ*j)*b₁

theorem test (hj : 1 ≤ j) (hθ : 0 < θ)
    (hs : Disjoint W₁ W₂) (hz : Disjoint (W₁ ∪ W₂) zone₀)
    (hf : Prediction Q k r₀ W₁ P F f b₁ η₀)
    (hv : Prediction Q k r₀ W₂ T G v b₁ η₀)
    (Y : (↥S → A) → Direction) (hy : Guard k 1 zone₀ Y (exp (H*j))) :
    testNorm k 1 (Q.law (F*G*Y) -
      Q.law (report (P.join T) (fun z => f z.1 * v z.2) * Y)) ≤ exp (-(D:ℝ)*j) := by
  rw [← report_mul]
  have h := (hf.link.mul hv.link hs).test hz (Initial.small_guard hθ j hy)
  exact (Expense.restore hθ k j _).trans
    ((mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans (loss hj D C R H θ))

theorem bound (hθ : 6*θ = δ) (u v : Direction)
    (hu : testNorm k 1 u ≤ exp ((σ+1)*W+3*θ*j))
    (hv : testNorm k 1 v ≤ exp ((σ+1)*W+3*θ*j)) :
    testNorm k 1 (u*v) ≤ exp (2*(σ+1)*W+δ*j) := by
  refine (map_mul_le_mul ..).trans ((mul_le_mul hu hv (apply_nonneg ..)
    (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add,← hθ]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double
end
