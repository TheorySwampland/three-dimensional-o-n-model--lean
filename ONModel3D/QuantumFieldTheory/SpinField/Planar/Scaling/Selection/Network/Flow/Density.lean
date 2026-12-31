module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The scalar density integrated over a region of new points. The sphere
around a new point is comparable to its distance from the diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

/-- The distance of a point to the items of a diagram, never less than the
size of an item. -/
def clearance (w : Family) (y : Point 2) : ℝ :=
  ⨅ i, max (radius (y - (w.2 i).center)) (w.2 i).first

theorem measurable_clearance : Measurable fun p : Family × Point 2 => clearance p.1 p.2 := by
  refine measurable_family_prod fun n => ?_
  change Measurable fun q : (Fin n → Item) × Point 2 =>
    ⨅ i, max (radius (q.2 - (q.1 i).center)) (q.1 i).first
  refine Measurable.iInf fun i => Measurable.max ?_ ?_
  · exact measurable_radius.comp (measurable_snd.sub (Item.measurable_center.comp
      ((measurable_pi_apply i).comp measurable_fst)))
  · exact Item.measurable_first.comp ((measurable_pi_apply i).comp measurable_fst)

theorem clearance_eq (w : Family) (y : Point 2) : clearance w y =
    reach (fun i => (w.2 i).center) (fun i => (w.2 i).first) (Volume.center y) :=
  iInf_congr fun i => by rw [Volume.dist_center]

namespace Frame

variable {κ : Type*} (F : Frame κ) {r : ℕ} {o : F.Tables}

/-- The period of a positive length. -/
def octave (x : ℝ) : ℤ := ⌊Real.logb F.period x⌋

theorem measurable_octave : Measurable F.octave := (Real.measurable_log.div_const _).floor

/-- An integer power of the period. -/
def tone (p : ℤ) : Spacing := ⟨F.period^p,zpow_pos F.period_pos p⟩

/-- The sphere around a new point, `m` periods below its distance from the
diagram. -/
def around (m : ℕ) (w : Family) (y : Point 2) : Sphere := (y,F.tone (F.octave (clearance w y) - m))

theorem measurable_around (m : ℕ) : Measurable fun p : Family × Point 2 => F.around m p.1 p.2 := by
  have h : Measurable fun p : ℤ => F.tone (p-m) := measurable_from_top
  exact measurable_snd.prodMk (h.comp (F.measurable_octave.comp measurable_clearance))

variable {Q : Type*} [MeasurableSpace Q]

/-- The kernel of a region: the inverse volume of the sphere. -/
def grain (m : ℕ) (σ : Q → Family) (Z : Set (Q × Point 2)) (p : (Q × Fin r) × Point 2) : ℝ :=
  Z.indicator (fun q => ((F.around m (σ q.1) q.2).2.val^3)⁻¹) (p.1.1,p.2)

theorem measurable_grain (m : ℕ) {σ : Q → Family} (hσ : Measurable σ) {Z : Set (Q × Point 2)}
    (hZ : MeasurableSet Z) : Measurable (F.grain (r := r) m σ Z) := by
  have h : Measurable fun q : Q × Point 2 => ((F.around m (σ q.1) q.2).2.val^3)⁻¹ :=
    ((measurable_subtypeVal.comp (measurable_snd.comp ((F.measurable_around m).comp
      ((hσ.comp measurable_fst).prodMk measurable_snd)))).pow_const 3).inv
  exact (h.indicator hZ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

/-- The place of a new point in a diagram which depends on a parameter. -/
def spot (m : ℕ) (σ : Q → Family) (p : (Q × Fin r) × Point 2) : Place r :=
  (σ p.1.1,(F.around m (σ p.1.1) p.2,p.1.2))

theorem measurable_place (m : ℕ) {σ : Q → Family} (hσ : Measurable σ) :
    Measurable (F.spot (r := r) m σ) := by
  have h : Measurable fun p : (Q × Fin r) × Point 2 => σ p.1.1 :=
    hσ.comp (measurable_fst.comp measurable_fst)
  exact h.prodMk (((F.measurable_around m).comp (h.prodMk measurable_snd)).prodMk
    (measurable_snd.comp measurable_fst))

/-- The weight of the density over a region. -/
def cover (r : ℕ) (σ : Q → Family) (hσ : Measurable σ) (A : Q → ℝ) (hA : Measurable A)
    (hA' : ∀ q, 0 < A q) : Weight (Q × Fin r) :=
  Weight.grow (F.diagram.pull (fun p : Q × Fin r => σ p.1) (hσ.comp measurable_fst))
    (fun p : Q × Fin r => A p.1) (hA.comp measurable_fst) (fun p : Q × Fin r => hA' p.1)

theorem spot_weight {E : F.Quantity o (Place r)} (hE : E.weight = F.placed r) (m : ℕ)
    {σ : Q → Family} (hσ : Measurable σ) :
    (E.pull (F.spot m σ) (F.measurable_place m hσ)).weight =
      (F.placed r).pull (F.spot m σ) (F.measurable_place m hσ) :=
  congrArg (fun c : Weight (Place r) => c.pull (F.spot m σ) (F.measurable_place m hσ)) hE

/-- Charge a single density reading to the ambient family before integrating.
The ambient weight can include the boundary shared with a complementary piece. -/
def denseAt (E : F.Quantity o (Place r)) (_hE : E.weight = F.placed r) (m : ℕ) (σ : Q → Family)
    (hσ : Measurable σ) (Z : Set (Q × Point 2)) (hZ : MeasurableSet Z) (A : Q → ℝ)
    (hA : Measurable A) (hA' : ∀ q, 0 < A q) (c : Weight Q) : F.Quantity o (Q × Fin r) :=
  Symbol.average volume (F.scale (E.pull (F.spot m σ) (F.measurable_place m hσ))
    ((c.pull Prod.fst measurable_fst).pull Prod.fst measurable_fst) (fun _ => 1) measurable_const)
    (c.pull Prod.fst measurable_fst) rfl
    (F.measurable_grain m hσ hZ) (hA.comp measurable_fst) (fun p => hA' p.1) F.bound_nonneg

/-- Integrate the density over a region which depends on a parameter. -/
def dense (E : F.Quantity o (Place r)) (hE : E.weight = F.placed r) (m : ℕ) (σ : Q → Family)
    (hσ : Measurable σ) (Z : Set (Q × Point 2)) (hZ : MeasurableSet Z) (A : Q → ℝ)
    (hA : Measurable A) (hA' : ∀ q, 0 < A q) : F.Quantity o (Q × Fin r) :=
  F.denseAt E hE m σ hσ Z hZ A hA hA' (F.diagram.pull σ hσ)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
