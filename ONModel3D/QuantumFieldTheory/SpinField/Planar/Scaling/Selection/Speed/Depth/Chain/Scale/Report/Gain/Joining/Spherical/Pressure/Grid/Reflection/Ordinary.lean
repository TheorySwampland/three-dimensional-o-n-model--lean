module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Direction

/-! The real microscopic coordinate reflects at its original price. This
also holds for scalar correction atoms supported on a set of ordinary cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection

open Finset Atlas Pressure.Geometry
open Spherical.Projection
open Spherical.Projection.Carrier
open scoped Classical
open Network.Flow
open Spherical.Projection.Registration (Model)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}

set_option maxHeartbeats 530000
set_option synthInstance.maxHeartbeats 120000

local notation "W₀" => Carrier.Common E
local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
open Reference Translation.Vacuum
open Reflected (reflect)
local notation "Φ" => (Reflected.change (E := E) Reflected.action)

open Grid.Orbit (Step)
variable {s : Step M E U n b ha k c D B p δ R Z H L C}
    {i : Finset (Cell (n*b))}
attribute [local irreducible] Geometry.source Cost.Stage.dispatch
open Orbit (mirror spatial)

theorem entry (v : Body n ha (W₀)) (t : Finset (Cell n)) :
    Record.coordinate t ((spatial n ha E).isometry v) =
      Φ (Record.coordinate (mirror t) v) := by
  by_cases ht : t ∈ active n A ha
  · exact Orbit.spatial_at v ht
  have hm : mirror t ∉ active n A ha := by
    intro hh
    have hh' := Orbit.mirror_live hh
    rw [Orbit.mirror_twice] at hh'
    exact ht hh'
  have zero (u : Finset (Cell n)) (hu : u ∉ active n A ha) (x : Body n ha (W₀)) :
      Record.coordinate u x = 0 := by
    rw [Record.coordinate,Canvas.atSet,dite_eq_right (show u ∉ (canvas n ha).live from hu)]
    rfl
  rw [zero t ht,zero (mirror t) hm,map_zero]

theorem moved_entry (v : Body n ha (W₀)) (t : Finset (Cell n)) :
    Record.coordinate (mirror t) ((spatial n ha E).isometry v) =
      Φ (Record.coordinate t v) := by
  rw [entry,Orbit.mirror_twice]

private theorem scalar_identity (f : Carrier.Common E ≃ₗᵢ[ℝ] Carrier.Common E)
    {e : Carrier.Common E} (he : f e = e) {c d : ℝ} (h : c = d) :
    c • e = f (d • e) := by
  rw [h,map_smul,he]

attribute [local irreducible] Cost.adjustment

variable (h : Orbit.Mirrored s)
local notation "X₁" => (s.x.axis s.m s.he)
local notation "R₁" => (Canvas.Reversal.isometry (spatial (n*b) ha E))
local notation "G₁" => blocks (contact (n*b) A ha)
include h

theorem fee (v : Body (n*b) ha (W₀)) (i : Finset (Cell (n*b))) :
    Carrier.scale b p k (mirror i).card (s.m.read (mirror i)) ((X₁).pick (mirror i) ((R₁) v)) =
      Carrier.scale b p k i.card (s.m.read i) ((X₁).pick i v) := by
  change Carrier.scale b p k (mirror i).card (s.m.read (mirror i))
    (Record.coordinate (mirror i) ((R₁) v)) =
    Carrier.scale b p k i.card (s.m.read i) (Record.coordinate i v)
  rw [moved_entry,Orbit.mirror_card,Carrier.scale,Carrier.scale,
    _root_.smul_apply,_root_.smul_apply,h.read]

theorem ordinary (v : Body (n*b) ha (W₀)) (j : Object (Cell (n*b))) :
    (X₁).image ((R₁) v) (show Object (Cell (n*b)) from atom mirror j) = Φ ((X₁).image v j) := by
  cases j with
  | inl i =>
    change Terms.centered s.m (mirror i) (Record.coordinate (mirror i) ((R₁) v)) =
      Φ (Terms.centered s.m i (Record.coordinate i v))
    rw [moved_entry,h.center]
  | inr t =>
    let f := fun y (i : Finset (Cell (n*b))) =>
      Carrier.scale b p k i.card (s.m.read i) ((X₁).pick i y)
    have hc (y : Body (n*b) ha (W₀)) (u : Finset (Finset (Cell (n*b)))) :
        (X₁).image y (.inr u) = Cost.adjustment (G₁) (f y) u • s.m.empty := rfl
    refine (hc ((R₁) v) (t.image mirror)).trans
      (Eq.trans ?_ (congrArg (Φ) (hc v t)).symm)
    have he : Cost.adjustment (G₁) (f ((R₁) v)) (t.image mirror) =
        Cost.adjustment (G₁) (f v) t :=
      (contact_map (n*b) ha).bundles.adjustment (a := f v) (b := f ((R₁) v)) (fee h v) t
    exact scalar_identity (Φ) h.empty he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
