module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Double.Test
import Mathlib.Tactic.Positivity

/-! Pair the two actual normalized magnetic forecasts with one guarded output. The orientation enters only in the second center. -/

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

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {B D : ℕ} {β : Group3 →* Equiv.Perm A} {q : Letters A}
    {hc : Meet.Mixing.Interior K}
    {hb : Baseline U s (-(j:ℤ))}
local notation "S₀" => domain m (C*j)
local notation "Q₀" => TreeJet.table hb S₀ x
local notation "N₀" => tolerance D C (Initial.fee w M) H θ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem reading (hj : 1 ≤ j) (hC : 1 ≤ C)
    (hθ : 0 < θ) (hδ : 6*θ = δ) (hε : 3*ε*C = θ)
    (hσ : 0 < σ) (hW : 0 ≤ W) (hw : 16 ≤ exp W)
    (hh : 4*M*w.C ≤ exp (θ*j)) (hM : 0 ≤ M)
    (hf : Expense.Marked β mark) (hZ : 0 ≤ Z) (hm : ∀ i u, |mark i u| ≤ Z)
    (hl : Initial.Late w 2 (C*j) Z)
    (ht : Initial.Stage w hc β 2 (C*j) k L B (Arm.test θ k j) (exp (-N₀*j)) Q₀)
    (ha : Estimate ν mark q U s (-(j:ℤ)) x k j L a.2.1 θ M)
    (hu : a.2.1 ≤ width m * width m^j)
    (hp : Placed m 2 (C*j) (reserve σ W a) a.1)
    (hz : Placed m 2 (C*j) (reserve σ W a) z)
    (h₀ : a.1 ∈ S₀) (h₁ : z ∈ S₀)
    (he : ‖z-a.1‖ = (a.2.1:ℝ))
    (ha₀ : (a.2.1:ℝ)*exp (-σ*W) ≤ ‖c-a.1‖)
    (ha₁ : (a.2.1:ℝ)*exp (-σ*W) ≤ ‖c-z‖)
    (hr₀ : 4*(r:ℝ) ≤ ‖c-a.1‖) (hr₁ : 4*(r:ℝ) ≤ ‖c-z‖) :
    Pair hb K mark x a z h₀ h₁ c r k C D (exp (2*(σ+1)*W+δ*j)) H := by
  have hd : 0 < reserve σ W a := (Nat.mul_pos
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
    (Nat.mul_pos (by decide : 0 < 32) (Layout.Room.positive _))).trans_le hp.room.fits
  have hle := hu.trans (Nat.mul_le_mul_left (width m) (Nat.pow_le_pow_right
    (Stress.Fixed.Construction.Mesh.Root.Block.width_pos _) (Nat.le_mul_of_pos_left _ hC)))
  obtain ⟨hsep,hzone⟩ := protection hσ hW hw hp he ha₀ ha₁ hr₀ hr₁ hz
  obtain ⟨u,_,hu₀,hu₁⟩ := ht.magnetic hp h₀ hM hle hf hZ hm hl ha
  obtain ⟨v,_,hv₀,hv₁⟩ := ht.magnetic hz h₁ hM hle hf hZ hm hl ha
  refine ⟨_,inferInstance,(hz.sample hc).join (hp.sample hc),
    fun t => v a.2.2 t.1 * u a.2.2 t.2,bundle hc hz hp hsep hzone,fun t => ?_,?_⟩
  · exact bound hδ _ _ (cost hθ hε hh hM hσ hW hd (hv₁ _ _))
      (cost hθ hε hh hM hσ hW hd (hu₁ _ _))
  exact test hj hθ hsep hzone (hv₀ a.2.2) (hu₀ a.2.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Double
end
