module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Path
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Build the point leg directly from the two concentric placements. Its cost depends only on the magnetic unit ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Restore.Terminal (point_mem)
open Wedge (tolerance)
open Exchange.Cost (Rate)
open Relay.Layout (Placed domain Readout)
open Relay.Positive (Estimate divisor inner Distance)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m N j L k s B n₀ : ℕ}
    {K : Channel (width m) A} {t : Rate k} {ρ : Spacing}
    {α C ε γ η M Z H χ D A₀ : ℝ} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥(domain m j) → A)} {hc : Meet.Mixing.Interior K}
    {U : ℤ → Expansion ℕ A X} {x : X} {q : Letters A}
    {lab : Fin 2 → A → ℝ}

local notation "a₀" => TreeJet.Layout.diameter (inner ρ)
local notation "a₁" => TreeJet.Layout.diameter ρ
local notation "l" => (-(j:ℤ))

open Fold.Lag.Puncture.Initial (Stage Late)
variable [MeasurableSingletonClass A] [Nonempty A]
    {w : Expense.Price ν m (t.high/2)}

set_option maxRecDepth 4096
set_option maxHeartbeats 2300000

theorem prepare (ha : Growth ν α C) (hρ : ρ.val ≤ 1)
    (st : Stage w hc β N j k L B (t.s j) (t.τ j) Q) (hl : Late w N j Z)
    (hM : 0 ≤ M) (hZ : 1 ≤ Z) (hf : Expense.Marked β lab) (hm : ∀ i x, |lab i x| ≤ Z)
    (hcap : cap C M Z m ≤ t.cap)
    (hB : 2*M*(C*(2/(inner ρ).val))*exp (3*(t.high/2)*j) ≤ t.B j)
    (hslot : Positive.Budget t j D A₀ ε χ)
    (ht : Transferable K B j k (t.s j) (tolerance k) (t.τ j) Q)
    (hs : StableLaw K B j k (t.s j) (tolerance k) (t.τ j) Q)
    (hu : ∀ n ≥ n₀, Distance m j n → Estimate ν lab q U s l x k j L n t.low M) :
    Active hc t N n₀ ρ Q lab U s x D A₀ := by
  intro a hn hd g e T V u f hz
  have hthin : (inner ρ).val ≤ 1 := by
    linarith only [Positive.inner_le ρ,hρ]
  obtain ⟨h₁,v,h₂,h₃⟩ := path (ρ := inner ρ) ha st hl g rfl hthin hM hZ hf hm
    hd.upper hcap hB (hu _ hn hd) rfl a.2.2
  have hg : 4*(a₀ a) ≤ a₁ a := by
    have he : 16*(a₀ a) ≤ a₁ a := by
      apply Nat.le_floor
      rw [Nat.cast_mul,Nat.cast_ofNat]
      refine (mul_le_mul_of_nonneg_left (Nat.floor_le
        (mul_nonneg (inner ρ).property.le (Nat.cast_nonneg a.2.1))) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (Positive.inner_le _) (Nat.cast_nonneg _)
    omega
  have he := placed (hc := hc) e g hslot hg st.budget ht hs h₂ h₁ h₃ hz
  have hf' : f = Positive.reading Q T V k (t.s j) (tolerance k) (t.B j) u :=
    Positive.child_eq K Q lab U x s t (a := a) (e.sensor hc).within (point_mem e)
  rw [hf']
  exact ⟨he.1,he.2,fun o => Positive.reading_zero ..⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
