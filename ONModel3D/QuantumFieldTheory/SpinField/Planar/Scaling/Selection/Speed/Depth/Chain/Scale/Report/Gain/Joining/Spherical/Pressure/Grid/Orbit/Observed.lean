module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Measure

/-! The two real board identities follow from one physical point reading
against arbitrary disjoint exteriors. Both boards use the same functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit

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
open Pressure.Convolution (Carried)
local notation "Φ" => (Reflected.change (E := E) Reflected.action)

open Spherical.Projection.Registration (vacuum)
open Reference Translation.Vacuum
variable {s : Step M E U n b ha k c D B p δ R Z H L C}
    {u : Fiber M E (n*b)} {y : Fiber M E n}
local notation "X₁" => (s.x.axis s.m s.he)
local notation "R₁" => (Canvas.Reversal.isometry (spatial (n*b) ha E))
local notation "R₀" => (Canvas.Reversal.isometry (spatial n ha E))
attribute [local irreducible] Geometry.source Cost.Stage.dispatch

open Seed.Cap.Occupied
open Letter.Period.Magnetic.Initial (Tested)
open Pressure.Convolution (lift)
variable {r : ℝ} {φ : Convolution.Space M r →ₗ[ℝ] ℝ}
local notation "ℓ" => Reading.letter M r E s.x.width s.w.positive p D k
local notation "ℓ₀" => Reading.letter M r E s.y.width s.w.positive p D k

structure Observed (s : Step M E U n b ha k c D B p δ R Z H L C)
    (u : Fiber M E (n*b)) (y : Fiber M E n)
    (φ : Convolution.Space M r →ₗ[ℝ] ℝ) : Prop extends Propagate s u y where
  room : 3*M.radius ≤ A
  tested : Tested fun x => φ (Convolution.project M r x)
  left : Reading.Measures s.x s.w.positive p D k φ
  right : Reading.Measures s.y s.w.positive p D k φ
  external : ∀ i : Cell (n*b), ∀ z ∈ u.space {i}, ∀ t : Finset (Cell (n*b)), ∀ O,
    Reading.near M n t O →
    (∀ j ∈ t, 2*(M.radius*((1/(n:ℝ))/2)) < dist i.center j.center) →
    φ (lift M (Reading.step_pos s.x.width) r (Spherical.Projection.Carrier.total z) *
      Convolution.project M r (M.raw r O)) =
    φ (lift M (Reading.step_pos s.w.width) r
      (Spherical.Projection.Carrier.total (s.w.point i z)) *
      Convolution.project M r (M.raw r O))

namespace Observed

variable [CompleteSpace E] (h : Observed s u y φ)
    (v : Body (n*b) ha (Carrier.Common E)) (hv : v ∈ u.states ha) (hn : ‖v‖ ≤ R+R)
include h hv hn
set_option maxHeartbeats 1140000

theorem exchange :
    let g := s.x.layer
    let c := s.combine
    Fusion.Exchange (blocks c.proximity) (Translation.Vacuum.next c.proximity g.G g.S)
      (activity g.G c.scalar.rank g.S (fun t => (c.scalar.a v t:ℂ)) (g.graph v))
      (c.r.original (c.label (c.scalar.ι v))) g.read := by
  refine Interpret.grid_exchange s.x s.y s.a s.q s.m s.he (ℓ) φ h.left hn ?_
  let T := Translation.Vacuum.next s.combine.proximity s.x.layer.G s.x.layer.S
  have hT : T ⊆ source n b A ha := by
    unfold Geometry.source
    exact Subset.refl _
  exact Reading.exchange_at s.x s.y s.a r s.q s.m s.he v h.unit s.take
    (fun _ hi => u.support _ _ (hv _ hi)) (h.toPropagate.focus hv)
    hT h.room φ h.tested
    (fun i => h.external i _ (h.toPropagate.input hv i))

theorem decode :
    let c := s.combine
    let l := s.y.layer
    ∀ t ∈ l.G.families l.S, s.x.layer.read (∏ j ∈ t, c.r.result (c.label (c.scalar.ι v)) j) =
      l.read (∏ j ∈ t, l.graph (c.transfer v) j) := by
  intro c l t ht
  refine Interpret.grid_decode s.x s.y s.a s.q s.m s.he (ℓ) φ h.left hn (ℓ₀) φ h.right t ?_
  refine congrArg φ (prod_congr rfl fun i hi => ?_)
  exact Reading.decode_at s.x s.y s.a r s.q s.m s.he v h.room hn
    (fun _ hj => Reading.assigned_near s.x s.y s.a s.q s.m s.he v
      (fun _ ha => h.toPropagate.original hv ha) (h.toPropagate.focus hv) hj)
    (fun _ hj => h.toPropagate.assigned hv hj)
    ((l.G.mem_families.mp ht).1 hi)

end Observed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit
end
