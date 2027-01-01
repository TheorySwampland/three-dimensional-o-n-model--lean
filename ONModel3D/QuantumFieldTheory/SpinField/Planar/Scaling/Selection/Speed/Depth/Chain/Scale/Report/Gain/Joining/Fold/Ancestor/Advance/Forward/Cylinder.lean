module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Pushed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the posterior of a true cylinder and charge the conditional difference on its physical block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Reference
open Meet.Taylor (kernel table)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Critical.Cut (box_subset)
open Update.Power (Pair)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s n M k r : ℕ} {K : Channel (width m) A} {p q : Letters A}
    (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) {f : Reverse.Test A n}
    {y : ℕ → Pair A s} {J : ℕ → Update.Layers A} {E B D : ℝ}

def pushed (hc : Meet.Mixing.Interior K) (f : Reverse.Test A n)
    (x : Word A (combine n m)) : Direction :=
  C (Overlap.pushTest hc n f x)

omit [Nonempty A] in
include hp in
theorem pushed_unit (hr : 0 < r) (hf : ∀ u, |f u| ≤ 1) :
    Posterior.Envelope p k r 1 (pushed hc f) :=
  Posterior.from_jet hp hr (unit_bound _ _ _ (u := Overlap.pushTest hc n f)
    fun x => (kernel (Meet.Terminal.support hc n) x).abs_mean_bound hf)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem mean_eq (hn : combine n m ≤ M) (f : Reverse.Test A n) :
    blockMean (kernel (Meet.Terminal.support hc M))
        (f ∘ extract ((le_combine n m).trans hn)) =
      pushed hc f ∘ extract (hn.trans (le_combine M m)) := by
  funext x
  have he := fine_read (Meet.Terminal.support hc M)
    (box_subset ((le_combine n m).trans hn))
    ((Meet.Terminal.support hc n).trans (box_subset (hn.trans (le_combine M m)))) x f
  exact congrArg C he

theorem projected (hn : combine n m ≤ M) (f : Reverse.Test A n) (y : ℕ → Pair A s) :
    reverseStep (table p hp (box (combine M m))) (kernel (Meet.Terminal.support hc M))
        (Marginal.weight (fun j => (y j).1) (combine M m))
        (blockMean (kernel (Meet.Terminal.support hc M))
          (f ∘ extract ((le_combine n m).trans hn))) =
      Posterior.projection hc hp y hn (pushed hc f) := by
  rw [mean_eq hc hn,reverse_projection hc hp y]

local notation "V" => Marginal.weight J M
local notation "ρ" => table q hq (box M)
local notation "π₀" => extract (Nat.div_le_self M 2)

set_option maxHeartbeats 900000 in
theorem cylinder (ht : K.push p = q) (hr : 0 < r)
    (h : Marginal.Sheet.Ready hc hp hq (fun j => (y j).1) J (Shift.outer M) k r E B)
    (hn : combine n m ≤ M) (hi : n ≤ M/4) (hf : ∀ u, |f u| ≤ 1)
    {g : Word A (M/2) → Direction}
    (hg : BoundedJet ρ k (2*(2*r)) D
      (Posterior.projection hc hp y hn (pushed hc f) - g ∘ π₀)) :
    BoundedJet ρ k r (fee E B D) (fun z =>
      conditional (ρ).mass (Shift.outer M) V
        (fun x => C (f (extract ((le_combine n m).trans hn) x))) z -
      conditional (ρ).mass (Shift.outer M) V (g ∘ π₀) z) := by
  obtain ⟨L,hl,_,hR,hV,_⟩ := h
  have hd : Disjoint (box n) (box M \ box (M/4)) :=
    disjoint_left.mpr fun _ hx hz => (mem_sdiff.mp hz).2 (box_subset hi hx)
  rw [← projected hc hp hn] at hg
  exact gap _ _ hr
    (independent (Meet.Terminal.support hc M) (box_subset ((le_combine n m).trans hn))
      sdiff_subset hd f)
    (fun _ => hf _) (output_box hp hq (Meet.Terminal.support hc M) ht)
    (Marginal.weight_one _ _) (Marginal.weight_one J M)
    (fun x z he => hl x.2 z.2 he) hR hV hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
