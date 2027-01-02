module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Assignment

/-! Read the real letters of the first registration and sum exactly the two
members of each fibre. The same graph classes are used by the second round. -/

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
open Seed.Cap.Occupied

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

variable (r : ℝ)

local notation "σ" => 1/((n*b:ℕ):ℝ)
local notation "ρ" => 1/(n:ℝ)
local notation "τ" => (ρ)/2

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Spherical.Projection.Carrier.Common E) (Spherical.Projection.Carrier.Common E) k b p c D H)
    (he : x.Even m)

local notation "ℓ" => letter M r E x.width w.positive p D k
local notation "ℓ₀" => letter M r E y.width w.positive p D k
local notation "Y" => (x.axis m he)
local notation "Ω" => Spherical.Projection.Carrier.Common E
local notation "λ₀" => (step_pos w.width)
variable (v : Body (n*b) ha (Spherical.Projection.Carrier.Common E))
theorem assigned_at (j : Cluster (n*b)) :
    q.assigned x y a m he v j =
      (2:ℝ)⁻¹ • placed (Draw.stage w a (Draw.side j)) ((Y).image v) (Draw.payload j) := by
  unfold placed
  by_cases h : admitted x.layer.G x.layer.S (Draw.payload j)
  · have h' : admitted (blocks (contact (n*b) A ha)) (active (n*b) A ha) (Draw.payload j) := h
    rw [ite_eq_left h']
    exact q.assigned_live x y a m he v j h
  have h' : ¬ admitted (blocks (contact (n*b) A ha)) (active (n*b) A ha) (Draw.payload j) := h
  rw [ite_eq_right h',smul_zero]
  exact q.assigned_dead x y a m he v j h

theorem placed_at (j : Cluster (n*b)) :
    Interpret.placed x y a q m he v (ℓ) j =
      lift M λ₀ r (total (q.assigned x y a m he v j)) :=
  registered M r x w.width w.positive p D k w.minimum (q.assigned x y a m he v) j

theorem before_at (h₀ : total m.empty = M.raw (σ) vacuum) (ht : ∀ i, m.take i = 1)
    (u : Cluster (n*b)) :
    Interpret.component x.layer.G x.layer.S (((Y).local_fee.field (q.parameters x)).a v)
      (Interpret.first x.board (ℓ) v) u = before w r ((Y).image v) u := by
  unfold Interpret.component before
  change part x.layer.G x.layer.S _ u = part x.layer.G x.layer.S _ u
  unfold Translation.Vacuum.part
  split
  next h =>
    exact prod_congr rfl fun i hi => (atom x r q m he h₀ ht v (h.subset hi)).symm
  rfl

theorem average_at {u : Cluster (n*b)} (hu : u ∈ source n b A ha) :
    (Draw.registration x y w a).original (Interpret.placed x y a q m he v (ℓ)) u =
      average w a r ((Y).image v) u := by
  have hd : u ∉ ({Draw.stamp u} : Finset (Cluster (n*b))) :=
    notMem_singleton.mpr (Draw.different hu)
  change ∑ j ∈ Translation.Vacuum.fiber (Draw.domain n b ha) Draw.payload u,
    Interpret.placed x y a q m he v (ℓ) j = _
  rw [Draw.options hu,sum_insert hd,sum_singleton,
    placed_at x y a r q m he v u,placed_at x y a r q m he v (Draw.stamp u),
    assigned_at x y a q m he v u,assigned_at x y a q m he v (Draw.stamp u),
    Draw.plain_side hu,Draw.plain hu,Draw.stamp_side,Draw.strip hu]
  unfold average
  rw [smul_add]
  simp only [map_smul]

theorem assigned_near (hz : ∀ j ∈ atoms x.layer.G x.layer.S,
      Carried (M.Valid Cell.center (σ) (Cost.visible j)) (total ((Y).image v j)))
    (hp : ∀ i : Cell (n*b), Carried (near M n {i})
      (total (w.point i ((Y).image v (.inl {i})))))
    {j : Cluster (n*b)} (hj : j ∈ Draw.domain n b ha) :
    Carried (near M n (unionChild (Draw.payload j))) (total (q.assigned x y a m he v j)) := by
  rw [assigned_at x y a q m he v j,map_smul]
  exact (located x (Draw.stage w a (Draw.side j)) ((Y).image v) hz hp (Draw.member.mp hj)).smul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
