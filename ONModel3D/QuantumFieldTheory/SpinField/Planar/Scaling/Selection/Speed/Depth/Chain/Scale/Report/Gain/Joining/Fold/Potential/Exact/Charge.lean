module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Last
import Mathlib.Tactic.Positivity

/-! The linear charge of an actual field with a small representative is negligible on the physical panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Meet (depth)
open Actual.Stream (dual)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans Step Start Inputs)
open Residual (reach_pos)
open scoped Topology

variable {g : Filter ℕ} {Z : ℕ → Letters A} {L : ℕ} {a t : ℕ → ℕ}
    {G : ∀ s : Time, Reverse.Row A (S s.1)} {U : Time → Layers A}
    {b c d e : ℝ} {u v f M : ℕ}

open Actual.Overlap (Setting Stable)
open Actual.Update (average)
open Actual.Update.Dual (reading reading_apply)
open Actual.Update.Clip (order scale_cost)
open Actual.Update.Ring (input)
open Actual.Polynomial (charge)
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)

def chargeOrder := order 1 2

theorem input_le : input 1 2 ≤ chargeOrder :=
  (le_sup (f := fun i => input i 2) (mem_range.mpr (Nat.lt_succ_self _))).trans
    (le_max_right ..)

theorem order_two : 2 ≤ chargeOrder :=
  ((Update.Ring.input_two 1 (by decide : 0 < 2)).trans (Update.Ring.input_le _ _)).trans input_le

omit [Nonempty A] in
theorem charge_eq {p z : Letters A} (hp : Lower p κ) (hz : ∀ R x, 0 < entries z R x)
    (ht : K.push p = z) (W : Layers A) (n : ℕ) :
    charge hc hκ hp n W = reading hc (positive hp hκ) 1 W (average hz n) := by
  apply LinearMap.ext
  intro f
  rw [reading_apply,Update.response_first hc _ hz ht]
  rfl

theorem charge_price (hr : Update.Ring.Physical ν δ) (hd : 0 < d) (m : ℕ) :
    ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
      [MeasurableSpace A] [BorelSpace A]
      {p z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hp : Lower p κ) (_hz : ∀ L x, 0 < entries z L x)
      {W : Layers A} {t : ℝ} (n : ℕ),
      Update.Ring.Step ν hc p z δ → 0 < t → Decays p chargeOrder d t W →
      Cost p chargeOrder 4 (C*t) (charge hc hκ hp n W) := by
  obtain ⟨_,_,C,hC,_,h⟩ := Update.Dual.result hr m 1 2 0 (by decide) hd zero_lt_one
  refine ⟨C,hC,?_⟩
  intro A _ _ _ _ _ _ p z K hi hp hz W t n hs ht hw
  have hu : Decays p (input 1 2) d 1 (t⁻¹ • W) := by
    simpa only [abs_of_pos (inv_pos.mpr ht),inv_mul_cancel₀ ht.ne'] using
      (hw.mono input_le le_rfl le_rfl).scale t⁻¹
  have ha := Update.Power.average_priced hz n (by decide : 0 < 2)
  have he : Cost p (input 1 2) (0+3*1) (1*C)
      (reading hi (positive hp hκ) 1 (t⁻¹ • W) (average hz n)) :=
    ⟨Update.Dual.reading_one,(h hi _ hz hs hu ha zero_le_one).1⟩
  rw [← charge_eq hp hz hs.push,one_mul] at he
  have hb := scale_cost (he.mono hC.le input_le (by decide : 0+3*1 ≤ 4) le_rfl) t
  rw [← map_smul,smul_inv_smul₀ ht.ne',abs_of_pos ht,mul_comm t] at hb
  exact hb

set_option maxHeartbeats 1500000 in
theorem charge_small (h : Setting ν δ hc β l y q S) (hr : Stable ν δ)
    (hp : Update.Ring.Physical ν δ) (hB : 0 < B) (hd : 0 < d) (he : 0 < e) (hb : 0 < b)
    (hv : ∀ᶠ s in slice l y B, Decays (q s) chargeOrder d 1 (V s))
    (ht : ∀ᶠ s in slice l y B, Rep (hh s) chargeOrder e (y s.1^3)
      b (y s.1^(-(u:ℝ))) (summed (q s) (V s))) :
    ∀ᶠ s in slice l y B, Cost (q s) chargeOrder 4 (y s.1^2)
      (charge hc hκ (hq s) (S s.1) (V s)) := by
  let P := fun s : Time => fun W : Layers A =>
    Decays (q s) (2*chargeOrder) e (y s.1^3) W ∧
      Shifts (hh s) (2*chargeOrder) b (y s.1^(-(u:ℝ))) (summed (q s) (V s) - summed (q s) W)
  let W := fun s => Classical.epsilon (P s)
  have hw : ∀ᶠ s in slice l y B, P s (W s) :=
    ht.mono fun s hs => Classical.epsilon_spec (p := P s) hs
  have hy := scale_slice h.positive B
  have hd' := lt_min hd he
  have hl : chargeOrder ≤ 2*chargeOrder := by omega
  have h₀ := Overlap.change (hκ := hκ) (hq := hq) h hr hB (le_refl 2) (le_refl 1)
    hd' hb 0 3 (u := u) (V := V) (H := W)
    (hv.mono fun _ h => h.mono le_rfl (min_le_left ..) le_rfl)
    (by
      filter_upwards [hw,hy.pos,hy.zero.eventually_le_const one_pos] with s hw hp hu
      exact hw.1.mono hl (min_le_right ..) (pow_le_one₀ hp.le hu))
    (hw.mono fun _ h => h.2.mono hl le_rfl le_rfl)
  obtain ⟨C,hC,h₁⟩ := charge_price (hκ := hκ) hp he m
  filter_upwards [h₀,hw,h.step le_rfl B hB,hy.pos,absorb_nat hy (by decide : 2 < 3) (1+C)]
    with s h₀ hw hs hy ha
  have hz := positive (hq (after s)) hκ
  have h₂ := h₁ hc (hq s) hz (S s.1) hs.1 (pow_pos hy _) (hw.1.mono hl le_rfl le_rfl)
  have h₃ := h₀ (average hz _) (Update.Power.average_priced hz _ (by decide))
  have h₄ : Cost (q s) chargeOrder 4 (y s.1^3)
      (charge hc hκ (hq s) (S s.1) (V s) - charge hc hκ (hq s) (S s.1) (W s)) := by
    rw [charge_eq _ hz hs.1.push,charge_eq _ hz hs.1.push]
    exact ⟨by rw [LinearMap.sub_apply,Update.Dual.reading_one,Update.Dual.reading_one,sub_zero],h₃⟩
  have h₅ := h₄.add h₂
  rw [sub_add_cancel] at h₅
  rw [add_mul,one_mul] at ha
  exact h₅.mono (by positivity) le_rfl le_rfl ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
