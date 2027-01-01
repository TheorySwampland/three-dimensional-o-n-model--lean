module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Probe
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The selected fixed list realizes the actual grid with one
uniform price and strict support on every cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)

open Reference.Observation (sine sine_bound)
open Letter.Packet.Field.Plane (mirrorField mirror_apply mirrorTest)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Stress (ConformalLaw)

variable {X t} {s : Resolution}


namespace Packet

variable (c : Packet X t n) (f : Sample windowRadius → SpinTest 2)

theorem continuous : Continuous (c.read f) := by
  refine continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)
  have h : Continuous (fun ω : Field 2 => ω (f (c.probe i))) := continuous_eval_const _
  exact h.mul (Real.continuous_sinc.comp (continuous_const.mul h))

theorem reflected : Continuous (c.read f ∘ mirrorField) :=
  c.continuous (mirrorTest ∘ f)

theorem localize {U : Set (Point 2)}
    (h : ∀ j, HasCompactSupport ⇑(f j) ∧ tsupport ⇑(f j) ⊆ U) :
    Measurable[info U] (c.read f) := by
  let : MeasurableSpace (Field 2) := info U
  refine measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
  have h' := evaluate (h (c.probe i)).1 (h (c.probe i)).2
  exact h'.mul (Real.continuous_sinc.measurable.comp (measurable_const.mul h'))

end Packet

namespace Selected

variable (c : Selected X t) {μ : FieldLaw 2}

def ceiling := ∑ j, (c.probes j).2.budget

theorem expense (j : Index Q Δ p) : 0 ≤ (c.probes j).2.budget :=
  mul_nonneg (abs_nonneg _) (prod_nonneg fun i _ => inv_nonneg.mpr
    (((c.probes j).2.frequency i).property.le))

def side (s : Resolution) (hc : ConformalLaw μ Δ) : Side s (Index Q Δ p) where
  B := c.ceiling
  nonneg := sum_nonneg fun j _ => c.expense j
  read m i j := (c.probes j).2.read (Recipe.send windowRadius s hc m i)
  continuous _ _ _ := Packet.continuous ..
  reflected _ _ _ := Packet.reflected ..
  bound m i j ω := ((c.probes j).2.bound _ ω).trans
    (single_le_sum (fun k _ => c.expense k) (mem_univ j))
  localize m i j := by
    have ht := Recipe.sends windowRadius s hc m i
    exact (c.probes j).2.localize _ fun y =>
      ⟨ht.compact y,s.place_support m i windowRadius ht (fun z => z.property.2) y⟩

def instrument (s : Resolution) (hc : ConformalLaw μ Δ) := (c.side s hc).instrument

theorem price (s : Resolution) (hc : ConformalLaw μ Δ) :
    (c.instrument s hc).B = c.ceiling := rfl

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
