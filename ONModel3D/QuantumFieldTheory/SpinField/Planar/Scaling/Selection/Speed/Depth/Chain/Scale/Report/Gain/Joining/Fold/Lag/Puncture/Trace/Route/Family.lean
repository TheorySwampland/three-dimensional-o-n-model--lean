module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Route.Path
import Mathlib.Tactic.Positivity

/-! Make a single choice of predictions at all intermediate radii. The same choices are then compared at every lower order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route

open Real Filter WordJet
open Expense (Price Position)
open Wedge (unit unit_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open TreeJet.Elevation (height)
open Relay.Layout (Placed)
open scoped Classical Topology

variable {ν : State} {m j d a l R N L n k : ℕ} {α C ε M K B η : ℝ} {p : Site}
    {w : Price ν m ε}

open TreeJet (Model)
open Selection.Observation.Estimate
attribute [local instance] Ring.finite

variable {A : Type} [Fintype A] {S : Finset Site} {Q : Model (↥S → A)}
    {Y : ∀ d, Placed m N j d p → Ring A S} {N₁ γ : ℝ}
    {X Z : Fin 2 → (↥S → A) → Direction}

theorem middle (u : Placed m N j l p) (v : Placed m N j R p)
    (d : ℕ) (h : 16*l ≤ d) (hd : d ≤ R) : Placed m N j d p :=
  Initial.reduced v hd (u.room.fits.trans (by omega))

abbrev Family (Y : ∀ d, Placed m N j d p → Ring A S) (u : Placed m N j l p)
    (v : Placed m N j R p) :=
  ∀ (d : ℕ) (h : 16*l ≤ d) (hd : d ≤ R),
    Fin 2 → (Y d (middle u v d h hd)).Out → Direction

def Bound (Q : Model (↥S → A)) (k : ℕ) (γ η : ℝ)
    (Y : ∀ d, Placed m N j d p → Ring A S) (X : Fin 2 → (↥S → A) → Direction)
    {u : Placed m N j l p} {v : Placed m N j R p}
    (f : Family Y u v) (L : ℕ) (K B : ℝ) (ν : State) :=
  ∀ d h hd, Priced Q k γ η (Y d (middle u v d h hd)) X (f d h hd) K (B*unit ν L d)

theorem family (s : Available w Q Y k L γ η M N₁)
    (hN : 2 ≤ N) (he : 0 ≤ η) (hM : 1 ≤ M) (hcost : 18*M ≤ exp (ε*w.q))
    (u : Placed m N j l p) (v : Placed m N j R p)
    (hB : 0 ≤ B) (hb : 1 ≤ B*unit ν L R) (ht : η*gross j K ≤ 1)
    {f : Fin 2 → (Y l u).Out → Direction}
    (hf : Trial Q k γ η (Y l u) X f K)
    (hm : ∀ i, (Y l u).charge.mass k γ (f i) ≤ B*unit ν L l) :
    ∃ g : Family Y u v, Bound Q k γ η Y X g L (gross j K) (price w j B) ν := by
  choose g hg using fun d h hd => reach s hN he hM hcost u hB ht hf hm
    (middle u v d h hd) h (hb.trans (mul_le_mul_of_nonneg_left (unit_decreases w.growth hd L) hB))
  exact ⟨g,hg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Route
end
