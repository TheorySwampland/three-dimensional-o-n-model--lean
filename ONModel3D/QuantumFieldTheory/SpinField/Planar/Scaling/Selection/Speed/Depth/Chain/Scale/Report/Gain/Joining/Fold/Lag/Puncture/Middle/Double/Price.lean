module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Double.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Mark.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Restore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the measured reference at the contact distance for either orientation. Shrinking both observation radii costs only the specified exponential in the reference window. -/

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

variable [MeasurableSpace A] {q : Letters A}

theorem estimate (hc : Consistent U s (-(j:ℤ)))
    (he : ∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := T) = Meet.Mixing.mean q T)
    (hr : Expense.Record K g j p)
    (hn : Whitney.Mark.Normal K g j mark p U s x k (Arm.test θ k j) γ)
    (hl : Λ ((p.get i).2.1*width L) ≤ M * Real.sqrt
      (Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark p q i) * Λ L) :
    Estimate ν mark q U s (-(j:ℤ)) x k j L (p.get i).2.1 θ M := by
  obtain ⟨hp,ht,_⟩ := hn i
  rw [Relay.Positive.measured_pair hc he] at hp
  rw [Leaf.normalizer_zero,Relay.Positive.measured_pair hc he,
    Relay.Positive.divisor_eq hc] at ht
  rw [Relay.Positive.reference hc he] at hl
  exact ⟨hr.distance i,hp,hl,ht⟩

theorem ratio (hg : Growth ν ξ H) (L : ℕ) (hσ : 0 < σ) (hW : 0 ≤ W)
    (hd : 0 < reserve σ W a) :
    Λ (width L*reserve σ W a) / Λ (width L*a.2.1) ≤ H*(2*exp ((σ+1)*W)) := by
  apply (div_le_iff₀ (leg_pos hg.free _)).mpr
  rw [Nat.mul_comm (width L),Nat.mul_comm (width L)]
  refine Expense.compare hg (Nat.mul_pos hd (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _))
    (Nat.mul_le_mul_right _ (reduced_le (add_pos hσ zero_lt_one) hW a)) ?_
  rw [Nat.cast_mul,Nat.cast_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (reduced_lower (a := a) (σ := σ+1) (W := W) hd)
    (Nat.cast_nonneg _)

theorem cost (hθ : 0 < θ) (hε : 3*ε*C = θ)
    (hh : 4*M*w.C ≤ exp (θ*j)) (hM : 0 ≤ M) (hσ : 0 < σ) (hW : 0 ≤ W)
    (hd : 0 < reserve σ W a) {u : Direction}
    (hu : testNorm k (Arm.test θ k j) u ≤
      2*M*exp (3*ε*((C*j:ℕ):ℝ))*(Λ (width L*reserve σ W a)/Λ (width L*a.2.1))) :
    testNorm k 1 u ≤ exp ((σ+1)*W+3*θ*j) := by
  rw [Nat.cast_mul,← mul_assoc,hε] at hu
  have he := hu.trans (mul_le_mul_of_nonneg_left (ratio w.growth L hσ hW hd)
    (by positivity))
  rw [show 2*M*exp (θ*j)*(w.C*(2*exp ((σ+1)*W))) =
    4*M*w.C*(exp (θ*j)*exp ((σ+1)*W)) by ring] at he
  refine (Expense.restore hθ k j _).trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_right hh (by positivity))) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double
end
