module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Cell

/-! The defect of the physical potential derivative is a finite sum of translation differences with a quantified remainder. -/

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

variable {P : Precision} {a w l k d : ℕ} {e B : ℝ} {H V : Layers A}
local notation "j₀" => Update.Fibre.order (d+1) k
local notation "I₀" => ((P.reserve+1)*j₀)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
include t hr in
theorem finite_turn (hh : Homogeneous q) (hh' : Homogeneous z)
    (hF : FrameAt P (Update.Ring.record hq L) (b ∘ Prod.snd) hz k (d+1) s l a w N)
    (he : 0 < e) (hB : B ≤ P.H)
    (hH : Decays q I₀ e B H) (hV : Decays q I₀ e B V)
    (ht : exp (-(e*s)) ≤ P.E) (hN : Within P (combine N m)) (h : Room m s a w N) :
    Turn P hh' hz k N (24*(d+2)+13)
      ((Hilbert.tests z).expand (box N) (defect hc hq N d H V)) := by
  have hk := hF.layout.order
  have hj := Update.Fibre.order_pos (d+1) hk
  obtain ⟨h₀,h₁⟩ := cell_cut (L := L) hq hh hj he hB hH ht hN h
  obtain ⟨h₂,h₃⟩ := cell_cut (L := L) hq hh hj he hB hV ht hN h
  have hd := cut_difference π₀ hk hF.layout.price h₀ h₂ h₁ h₃
  have hu := (hF.send N).turn_direct (hh := hh') hk hd
  have hv := exchange (tilt (U := U) hN h H) (tilt (U := U) hN h V) hF hh'
  have hw := hu.add hv hk
  erw [sub_add_cancel] at hw
  rw [defect_tape t hr hq hz (hF.send N)]
  exact (hw.smul (fraction_bound d)).relax (by rw [fibre_exponent]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Variation
end
