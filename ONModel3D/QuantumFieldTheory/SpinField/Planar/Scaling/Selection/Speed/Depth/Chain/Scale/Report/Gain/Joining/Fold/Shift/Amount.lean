module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Delay

/-! Deduce the centered estimate for every unit displacement with a common finite cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Actual.Update (Layers)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {s k r n N M : ℕ} {v : Site} {d D c B δ : ℝ} {H : ℕ → Layers A}

open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop atSite Sees chart localChart table_crop add_inside neg_inside)
open Chain.Scale.Report.Gain (ReadsOn)
open StatisticalMechanics (mem_move)
open Critical.Cut (box_subset)
open Real (exp)

local notation "τ" => StatisticalMechanics.move


open Energy (Budget near ceiling premium reserve)
open Word.Survey (Sheet innerSheet)
local notation "P₀" => table

variable {hq : ∀ S y, 0 < entries q S y}
    {f : Word A (2*N) → ℝ} {h : τ v (box (4*N)) ⊆ box M}

variable {U : Reference.Expansion ℕ A X} {x : X} {L : ℝ}

def amount (k N M : ℕ) (d D c B L δ : ℝ) :=
  (1+tariff k M D)*δ + L*delay k N M d D c B

theorem centered (hb : Budget q H k r d D)
    (hc : Centered q hq U s k x M H r δ) (hn : 32 ≤ N) (hm : 32*N ≤ M)
    (hv : ‖v‖ ≤ 1) (hr : 0 < r) (h : τ v (box (4*N)) ⊆ box M)
    (hf : ∀ y, |f y| ≤ 1) :
    let p := table q hq (box M)
    |coeff k (reading p (relative q U s x (box M))
      (centeredTest p (outer M) (Marginal.weight H M)
        (packet q hq H f ∘ crop h)))| ≤ (1+tariff k M D)*δ := by
  have he : τ v (box (4*N)) ⊆ box (M/2) := move_inside (unit_site hv) (by omega)
  have heq : packet q hq H f ∘ crop h =
      (packet q hq H f ∘ crop he) ∘ extract (Nat.div_le_self M 2) := rfl
  intro p
  rw [heq]
  exact hc _ (le_add_of_nonneg_right (tariff_nonneg _ _ hb.positive)) _
    (lifted (table_crop hq hb.homogeneous he).mean
      (packet_price hq hb hr (by omega) (by omega) hf))

theorem settle (hb : Budget q H k r d D) (hs : Screen q hq c B)
    (hc : 0 < c) (hB : 0 ≤ B) (hn : 32 ≤ N) (hm : 32*N ≤ M) (hv : ‖v‖ ≤ 1)
    (hr : 0 < r) (hU : Lattice.Compatible U)
    (hl : BoundedJet (table q hq (box M)) k 2 L (relative q U s x (box M)))
    (hC : Centered q hq U s k x M H r δ) (hf : ∀ y, |f y| ≤ 1) :
    |coeff k (reading (table q hq (box (4*N))) (translated q U s x v (box (4*N)))
      (packet q hq H f))| ≤ amount k N M d D c B L δ := by
  have h : τ v (box (4*N)) ⊆ box M := move_inside (unit_site hv) (by omega)
  rw [lift_reading hq hb.homogeneous hU h]
  exact uncenter (outer M) (Marginal.weight H M) _ hl
    (centered hb hC hn hm hv hr h hf) (delay_bound hb hs hc hB hn hm hv h hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift
end
