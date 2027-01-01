module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Relay.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Panel.Tilt
import Mathlib.Tactic.Ring

/-! On the private history, the truncated extensive energy has exactly the required bulk and an exterior remainder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation

open Finset UniqueCFT.Report Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central)
open Actual.Update.Power (extensive centralMap extract)
open scoped Classical

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m s n N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {q z : Letters A} {r : Route A (Word A m)}
    {L : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    (t : Track A r L b G) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

local notation "ρ" => tape (blockTable q hq m N) L
local notation "π₀" => terminal (b ∘ Prod.snd (α := Word A m))
local notation "τ" => (Update.Fibre.fine (A := A) (m := m) (U := U) (s := N))

open Chain.Scale.Report.Gain.Carrier (Decays)
open Real (exp)

variable {P : Precision} {a w j : ℕ} {e B : ℝ} {H : Layers A}

omit [Fintype A] [Fintype U] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem tilt (hN : Within P (combine N m)) (h : Room m s a w N) (H : Layers A) :
    Tilt P a w (energy (stub P H s) (combine N m) ∘ τ)
      (cellHistory (U := U) P m s H) := by
  obtain ⟨hs,ha,hm⟩ := h.size_bound hN
  have hf : ∀ x, |localBlock P m s H x| ≤ P.H^4 := chunk_bound hm hs H
  let Z := fun x : Word (Word A m) N =>
    energyBlock P s H x - bulk a (localBlock P m s H) x
  have he : Outside w Z := h.energy_gap P H
  have hb (x : Word (Word A m) N) : |Z x| ≤ P.H^8 :=
    (P.abs_sub (energy_bound hN H s _) (bulk_bound ha hf x)).trans (P.pow_mono (by decide))
  refine ⟨fun x => (hf _).trans (P.pow_mono (by decide)),
    fun x => Z (Prod.fst ∘ x),fun _ _ hxy => he _ _ fun i hi =>
      congrArg Prod.fst (hxy i hi),fun _ => hb _,?_⟩
  funext x
  unfold cellHistory
  simp only [Pi.add_apply,Z,bulk,placed_tape,add_sub_cancel]
  rfl

omit [Nonempty A] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem cell_cut (hh : Homogeneous q) (hj : 0 < j) (he : 0 < e) (hB : B ≤ P.H)
    (hH : Decays q ((P.reserve+1)*j) e B H) (ht : exp (-(e*s)) ≤ P.E)
    (hN : Within P (combine N m)) (h : Room m s a w N) :
    Update.Fibre.Cut P ρ j (energy H (combine N m) ∘ τ)
      (energy (stub P H s) (combine N m) ∘ τ) ∧
    Update.Fibre.Cut P ρ j (central m N H ∘ τ) (placed (cellHistory P m s H) N 0) := by
  have hs : s ≤ N := (Nat.le_add_left ..).trans h.cover
  have h₁ := Update.Ring.cut_panel hq L hh hj he hB hH ht h.cutoff hN 0
  have h₂ := Update.Ring.cut_root hq L hh hj he hB hH ht hs hN
  rw [← placed_root] at h₂
  refine ⟨?_,h₂⟩
  have hw : (Update.Ring.panel P H s (∅ : Finset (Fin (0+1))) :
      Word (Word A m × U) N → ℝ) = energy (stub P H s) (combine N m) ∘ τ :=
    funext (Update.Ring.empty P H 0 h.cutoff)
  rwa [hw] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
