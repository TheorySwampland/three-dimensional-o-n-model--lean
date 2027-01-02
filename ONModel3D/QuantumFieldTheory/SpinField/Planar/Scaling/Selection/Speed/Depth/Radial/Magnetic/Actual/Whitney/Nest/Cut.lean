module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest.Energy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Truncate the two pressure sums before adding them. Their cut errors are measured in the original input marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {R : Route A (Word A m)} {L : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U}

variable (hq : ∀ S x, 0 < entries q S x) (t : Word A m → Law U)

omit [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty A] in
theorem single (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (he : exp (-(δ*r)) ≤ P.E)
    (hr : r ≤ combine N m/16) (hN : Within P (combine N m)) (d : ℕ) :
    Moment (record hq t N) k (P.err 3)
      (energy H (combine N m) ∘ Update.Fibre.fine -
        panel P H r (∅ : Finset (Fin (d+1)))) := by
  have h := ((marginal hq t N).moment _).mpr (energy_error hq hh hk hd hD hf he hN)
  refine h.dom fun x => ?_
  rw [Pi.sub_apply,Function.comp_apply,empty P H d hr]

omit [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty A] in
theorem cut (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (hv : Decays q ((P.reserve+1)*k) δ D V)
    (he : exp (-(δ*r)) ≤ P.E) (h : s ≤ N)
    (hr : r ≤ combine s m/16) (hN : Within P (combine N m)) (d : ℕ) :
    Update.Fibre.Cut P (record hq t N) k (total h H V m ∘ Update.Fibre.fine)
      (mask P H V r h (∅ : Finset (Fin (d+1)))) := by
  have h₀ := combine_mono m h
  have hr₀ := hr.trans (Nat.div_le_div_right h₀)
  have hs := hN.lower h₀
  refine ⟨fun x => ?_,?_⟩
  · rw [mask,Pi.add_apply,Function.comp_apply,empty P H d hr₀,empty P V d hr]
    exact P.abs_add (energy_bound hN ..) (energy_bound hs ..)
  have h₁ := single hq t hh hk hd hD hf he hr₀ hN d
  have h₂ := ((restriction hq t hh h).moment _).mpr (single hq t hh hk hd hD hv he hr hs d)
  refine ((h₁.add h₂ hk).mono ((P.err_pair zero_le_two (by norm_num) _ _).trans
    (P.err_mono (by decide)))).dom fun x => le_of_eq (congrArg abs ?_)
  simp only [total,mask,Pi.add_apply,Pi.sub_apply,Function.comp_apply]
  change _ + energy V (combine s m) (Update.Fibre.fine (extract h x)) - _ = _
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Nest
end
