module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Recenter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Near entries give the comparison with the translated row.
Both orders of a distant pair give exponentially small entries. -/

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

open Critical.Cut (box_subset)
open Real (exp)
open Meet.Reading (Hilbert project)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (grouped)
open NonGaussian
local notation "Ω" => SpinConfiguration 2

variable {m n N s k : ℕ} {u v z : Site} {ν : ProbabilityMeasure Ω}
    {κ δ d D c C M : ℝ} {p : Marginals F} {K : F → Law U} {b : U → A}
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {hq : ∀ S x, 0 < entries q S x}

variable [Nonempty A] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {r : Route A F} {G : Book F U}

theorem Track.stay (t : Track A r K b G)
    (he : ∀ j, LocalEntries G (p j) K d D) (h : Display p K b hq c C) (hh : Homogeneous q)
    (hk : 0 < k) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C)
    (hs : 16 ≤ s) (hn : 24*s ≤ n) (hle : n ≤ N) (hN : N ≤ 128*s)
    (hv : v ∈ box (2*s)) (hM : 0 < M)
    (hb : ∀ j ≤ N, ∀ x W S, |G (box j) (p j) x W S| ≤ M) (μ ρ : Schedule) :
    NormLE q k (priceError k s M d D c C)
      (price p K b hq G μ ρ N 0 v - price p K b hq G μ ρ n 0 v) := by
  have h₀ : (0:Site) ∈ box (2*s) := Critical.mem_box_norm.mpr (by simp)
  have hw : StatisticalMechanics.move 0 (box n) ⊆ box N := by
    rw [Tier.move_zero]
    exact box_subset hle
  have hi := t.recenter he h hh hk hD hc hC hs hn hle hN h₀ hv hw hM hb μ ρ
  rwa [zero_add,Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply] at hi

theorem Track.adjacent (t : Track A r K b G)
    (he : ∀ j, LocalEntries G (p j) K d D) (h : Display p K b hq c C) (hh : Homogeneous q)
    (hk : 0 < k) (hD : 0 ≤ D) (hc : 0 < c) (hC : 0 ≤ C)
    (hs : 16 ≤ s) (hn : 64*s ≤ N) (hN : N ≤ 128*s) (hv : v ∈ box (2*s))
    (hM : 0 < M) (hb : ∀ j ≤ N, ∀ x W S, |G (box j) (p j) x W S| ≤ M) (μ ρ : Schedule) :
    NormLE q k (2*priceError k s M d D c C)
      (price p K b hq G μ ρ N (-v) 0 - translate hh (-v) (price p K b hq G μ ρ N 0 v)) := by
  have h₁ := t.recenter he h hh hk hD hc hC hs (n := 32*s) (by omega)
    (by omega) hN (neg_inside hv) hv (move_inside (neg_inside hv) (by omega)) hM hb μ ρ
  rw [neg_add_cancel] at h₁
  have h₂ := t.stay he h hh hk hD hc hC hs (n := 32*s) (by omega) (by omega) hN hv hM hb μ ρ
  have h₃ := h₂.reverse.shift hh (-v)
  rw [map_sub] at h₃
  rw [two_mul]
  exact h₁.chain h₃ hk

theorem Track.distant (t : Track A r K b G)
    (he : ∀ j, LocalEntries G (p j) K d D) (h : Display p K b hq c C)
    (hk : 0 < k) (hD : 0 ≤ D) (hs : 16 ≤ s) (hn : s ≤ N) (hN : N ≤ 128*s)
    (hv : v ∈ box N) (hf : v ∉ box (2*s))
    (hM : 0 ≤ M) (hb : ∀ x W S, |G (box N) (p N) x W S| ≤ M) (μ ρ : Schedule) :
    NormLE q k (tileError k s M d D) (price p K b hq G μ ρ N v 0) ∧
    NormLE q k (tileError k s M d D) (price p K b hq G μ ρ N 0 v) := by
  let W := box N \ box s
  have hw : Window N s v W :=
    ⟨hs,hn,hN,mem_sdiff.mpr ⟨hv,fun hv' => hf (box_subset (by omega) hv')⟩,
      sdiff_subset,.inr ⟨rfl,hf⟩⟩
  have h₀ : (0:Site) ∈ box N := Critical.mem_box_norm.mpr (by simp)
  have h₁ : (0:Site) ∉ W :=
    fun hx => (mem_sdiff.mp hx).2 (Critical.mem_box_norm.mpr (by simp))
  refine ⟨(h.send N).prediction hk (t.tile_far (he N) hk hD hw h₀ h₁ hM hb μ ρ),
    (h.send N).prediction hk ?_⟩
  exact (t.tile_far (he N) hk hD hw h₀ h₁ hM hb ρ μ).dom
    fun x => le_of_eq (congrArg abs (μ.cross_comm ρ h₀ hv _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
