module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Atoms

/-! First group the signed measures at each occupied site.
For an array of atoms, all subsequent products are ordinary products. -/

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

variable {X t}

open Metric

variable {μ : FieldLaw 2} (s : Resolution) (hc : ConformalLaw μ Δ)
    (m : ℕ)
namespace Selected
open Expansion

variable (c : Selected X t) (S : Finset (Fin (s.count m))) (a : S → Index Q Δ p)

open Mark (token)
variable (k : Fin (Expansion.count (c.width s m S a)) → ℕ) (x : Tuple k)

def slot (i : S) (j : Fin (c.width s m S a i)) :=
  Fintype.equivFin (Copies (c.width s m S a)) ⟨i,j⟩

def grouped (i : S) :=
  (c.probes (a i)).2.diagram (fun j => k (c.slot s m S a i j))
    (fun j => x (c.slot s m S a i j))

theorem entry (i : S) (j : Fin (c.width s m S a i)) :
    c.array s hc m S a (c.slot s m S a i j) = (c.probes (a i)).2.input s hc m i j := by
  rw [array,slot,Equiv.symm_apply_apply]
  rfl

theorem grouping :
    c.pack s m S a (fun j => point η
      (t.layout.diagram (fun _ => (c.array s hc m S a j).color) (x j))) =
      fun i => point η (c.grouped s m S a k x i) := by
  funext i
  unfold pack
  dsimp only
  rw [grouped,Packet.diagram,← Letter.Period.Magnetic.Placement.Layout.product_point
    _ η X.h.fit.one X.h.upper]
  refine congrArg _ ?_
  funext j
  change point η (t.layout.diagram (fun _ => (c.array s hc m S a
    (c.slot s m S a i j)).color) (x (c.slot s m S a i j))) = _
  erw [c.entry s hc m S a i j]
  rfl

theorem grouped_plain (hx : ∀ j, Good t.q (x j)) (i : S) :
    Plain (c.grouped s m S a k x i).val :=
  (c.probes (a i)).2.diagram_plain _ _ (fun j => hx (c.slot s m S a i j))

theorem combined (hx : ∀ j, Good t.q (x j))
    (hp : ∀ j l, 0 < (c.array s hc m S a j).scale (x j l)) :
    Mark.affine ℝ (origin,windowRadius) (∏ i : S, s.deck m i (c.grouped s m S a k x i).val) =
      ∏ j, ∏ l, token ℝ (Expansion.magnetic t (c.array s hc m S a) k x j l (hp j l)) := by
  let e := Fintype.equivFin (Copies (c.width s m S a))
  let g := fun j => ∏ l, token ℝ (Expansion.magnetic t (c.array s hc m S a) k x j l (hp j l))
  rw [map_prod,← e.prod_comp g,Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  let p' := (c.probes (a i)).2
  let k' := fun j => k (c.slot s m S a i j)
  let x' : Tuple k' := fun j => x (c.slot s m S a i j)
  have h' (j) (l : Fin (k' j)) : 0 < (p'.input s hc m i j).scale (x' j l) := by
    unfold p'
    rw [← c.entry s hc m S a i j]
    exact hp _ _
  refine (p'.deck_diagram s hc m i k' x' (fun j => hx _) h').trans ?_
  refine prod_congr rfl fun j _ => prod_congr rfl fun l _ => ?_
  refine congrArg (token ℝ) (Prod.ext ?_ (Prod.ext (Subtype.ext ?_) ?_))
  · exact congrArg (fun v : Input Δ => v.site (x' j l)) (c.entry s hc m S a i j).symm
  · exact congrArg (fun v : Input Δ => v.scale (x' j l) * (t.layout.unitAt (x' j) l).val)
      (c.entry s hc m S a i j).symm
  exact congrArg Input.color (c.entry s hc m S a i j).symm

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
