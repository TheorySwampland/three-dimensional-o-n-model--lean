module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Assembly

/-! Outside the isolated point case, a first component is transported as
one actual graph measure. Its tight support is retained after repricing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Spherical.Projection.Carrier.Common E)) (y : Record n ha (Spherical.Projection.Carrier.Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 140000

open Pressure.Convolution (Carried lift)
open Spherical.Projection.Registration (vacuum)


theorem child_region {X : Type} {u : Finset (Object X)} {i : Object X} (hi : i ∈ u) :
    regionOf i ⊆ unionChild u := subset_biUnion_of_mem regionOf hi

theorem source_live {u : Cluster (n*b)} (hu : u ∈ source n b A ha) :
    u.Nonempty := (mem_filter.mp hu).2.1

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable {u : Cluster (n*b)} (r : ℝ)

local notation "σ" => (1/((n*b:ℕ):ℝ))
local notation "ρ" => (1/(n:ℝ))
local notation "ε" => (step_pos (Nat.mul_pos w.width w.positive))
local notation "λ₀" => (step_pos w.width)
theorem component_measure (hu : u ∈ source n b A ha)
    (hd : admitted (blocks (contact (n*b) A ha)) (active (n*b) A ha) u)
    (h : ¬ ∃ i : Finset (Cell (n*b)), u = {.inl i})
    (z : Object (Cell (n*b)) → Spherical.Projection.Carrier.Common E)
    (hz : ∀ j ∈ u, Carried (M.Valid Cell.center σ (Cost.visible j)) (total (z j))) :
    let : Nonempty ↥u := (source_live hu).to_subtype
    total (w.dispatch hu fun i => z i.val) =
      M.collect ρ ↥u (fun i => Convolution.reprice M ε ρ (total (z i.val))) := by
  have he : w.target u = output (Cell.parent w.positive) u := by
    rw [Cost.Stage.target,seat,dite_eq_right
      (show ¬ shrink b u from fun h' => h ⟨h'.choose,h'.choose_spec.1⟩)]
  let : Nonempty ↥u := (source_live hu).to_subtype
  have hy (i : u) : (regionOf i.val).image (Cell.parent w.positive) ⊆ w.target u := by
    rw [he]
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact parent_mem _ (child_region i.property hx)
  rw [Cost.Stage.dispatch,dite_eq_right h]
  exact Convolution.assembly_reprice w.width w.scale w.threshold w.room w.S (w.P _)
    w.positive (Cost.pieces_connected hu) ε (fun i => z i.val)
    (fun i => hz i.val i.property) (fun i => Cost.visible_subset i.val)
    (Cost.visible_gap w.gap hd) hy

theorem lift_shift {s t : ℝ} (M : Model F) (hs : 0 < s) (ht : 0 < t)
    (x : Letter.Period.Magnetic.N Mixed.Graph) :
    lift M ht r (Convolution.reprice M hs t x) = lift M hs r x :=
  congrArg (Convolution.project M r) (Convolution.reprice_twice M hs ht r x)

theorem nonpoint (hu : u ∈ source n b A ha)
    (hd : admitted (blocks (contact (n*b) A ha)) (active (n*b) A ha) u)
    (h : ∀ i : Cell (n*b), u ≠ {.inl {i}})
    (z : Object (Cell (n*b)) → Spherical.Projection.Carrier.Common E)
    (hz : ∀ j ∈ u, Carried (M.Valid Cell.center σ (Cost.visible j)) (total (z j))) :
    let y := total (w.dispatch hu fun i => z i.val)
    Carried (near M n (unionChild u)) y ∧
      lift M λ₀ r y = ∏ j ∈ u, lift M ε r (total (z j)) := by
  by_cases hm : ∃ i : Finset (Cell (n*b)), u = {.inl i}
  · obtain ⟨i,rfl⟩ := hm
    have hc : (contact (n*b) A ha).Connected i :=
      Cost.pieces_connected hu ⟨.inl i,mem_singleton_self _⟩
    have hh : i.card ≠ 1 := fun he => (card_eq_one.mp he).elim
      fun j hj => h j (by rw [hj])
    have hx : Carried (M.Valid Cell.center σ i) (total (z (.inl i))) :=
      hz _ (mem_singleton_self _)
    dsimp only
    rw [w.dispatch_single,Cost.Stage.aloneOp,dite_eq_left hc,ite_eq_right hh,
      Convolution.assign_reprice w.width w.scale w.threshold w.room w.S _ _ hc ε _ hx,
      child_singleton,prod_singleton,lift_shift]
    exact ⟨(hx.reprice M ε ρ).mono fun _ hg => tighter w.width w.scale hg,rfl⟩
  let : Nonempty ↥u := (source_live hu).to_subtype
  dsimp only
  rw [component_measure w hu hd hm z hz]
  constructor
  · refine Carried.collect M ρ (fun j : u => (hz j.val j.property).reprice M ε ρ)
      fun g hg => tighter w.width w.scale ?_
    exact Model.combine hg (Cost.visible_gap w.gap hd) fun j =>
      (Cost.visible_subset j.val).trans (child_region j.property)
  rw [Convolution.lift_collect,← prod_coe_sort u (fun j => lift M ε r (total (z j)))]
  exact prod_congr rfl fun _ _ => lift_shift r M ε λ₀ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
