module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Receive
import Mathlib.Tactic.Positivity

/-! Early observations on a physical update are controlled for all
stationary schedules, with a single choice of the history alphabet. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Tier (Route)
open Meet.Taylor (table)
open Real (log)
open scoped Classical

variable {F C A : Type} [Fintype F] [Fintype C] [Fintype A] {V : Finset Site}

open MeasureTheory

variable {U : Type} [Fintype U]

open Recovery.Letter (Sensor)
open Tier (duo coarse)
open Real (exp)
local notation "Ω" => SpinConfiguration 2

variable {m n N s L : ℕ} {κ δ d D : ℝ} {ν : ProbabilityMeasure Ω} {P : Sensor F 0 L}

open NonGaussian
open Recovery.Layer.Band.Tree (grouped)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}

variable {K : Channel (width m) A} {hc : Meet.Mixing.Interior K} {B : ℕ → ℝ}
    {r : Route A (Word A m)} {J : Word A m → Law U} {G : Book (Word A m) U}

theorem Update.suitable (r : Route A (Word A m)) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1) :
    ∃ ε > (0:ℝ), ε ≤ κ ∧ ε ≤ 1 ∧ ∀ (s : Update ν hc κ δ B),
      r.Valid (grouped s.P m) δ → Suitable r (grouped s.P m) ε δ := by
  obtain ⟨u,hu,ht⟩ := Balance.suitable r
  let ε := min κ (min u (κ^(box m).card))
  have ha : ε ≤ κ := min_le_left _ _
  refine ⟨ε,lt_min hκ (lt_min hu (by positivity)),ha,ha.trans hκ',fun s hx => ?_⟩
  refine ht ((min_le_right _ _).trans (min_le_left _ _))
    (Tier.grouped_repeated s.base.repeated m) ?_ hx
  intro σ i y
  have he : ε ≤ κ^(box m).card := (min_le_right _ _).trans (min_le_right _ _)
  exact he.trans (Tier.grouped_floor hκ s.base.floor m σ i y)

theorem Track.preview (t : Track A r J b G) {ε : ℝ} (h : InteriorControl ν ε δ d D)
    (hd : 0 ≤ d) (hD : 0 ≤ D) (s : Update ν hc κ δ B)
    (ht : Suitable r (grouped s.P m) ε δ) :
    (∀ N, LocalEntries G (blockTable s.p s.base.entries_pos m N) J d (r.length*(2*D))) ∧
    ∀ μ : Schedule, Screened μ r s.p s.base.entries_pos d (2*D) := by
  have hi := t.controls h hd hD (consistent_group s.base s.hh m) ht
  constructor
  · intro N
    rw [block_field s.base]
    exact (hi N).1
  intro μ N
  rw [block_field s.base]
  exact (hi N).2 μ

theorem control (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → ∃ d > (0:ℝ), ∃ D > (0:ℝ),
    ∀ {δ : ℝ}, δ ≤ δ₀ → InteriorControl ν κ δ d D := by
  obtain ⟨δ₀,hδ₀,h⟩ := stability hν
  refine ⟨δ₀,hδ₀,fun κ hκ => ?_⟩
  obtain ⟨d,hd,D,hD,hs⟩ := h κ hκ
  refine ⟨d,hd,D,hD,?_⟩
  intro δ he F C _ _ _ _ _ _ _ _ L P K hr
  exact hs he hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
