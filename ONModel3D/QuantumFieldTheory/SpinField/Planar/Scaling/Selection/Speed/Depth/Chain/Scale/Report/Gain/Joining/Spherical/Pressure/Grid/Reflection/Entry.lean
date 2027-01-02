module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Original
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Decode

/-! The coefficient of each parent support transforms in the common
commutative algebra. This gives equality prior to taking any products
or applying the terminal test. -/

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
open Spherical.Projection.Registration (vacuum)
open Seed.Cap.Occupied
open Pressure.Convolution (Carried lift)
variable (h : Orbit.Mirrored s)
local notation "X₁" => (s.x.axis s.m s.he)
local notation "R₁" => (Canvas.Reversal.isometry (spatial (n*b) ha E))
local notation "R₀" => (Canvas.Reversal.isometry (spatial n ha E))
local notation "G₁" => blocks (contact (n*b) A ha)
local notation "S₁" => active (n*b) A ha
local notation "A₁" => atoms (blocks (contact (n*b) A ha)) (active (n*b) A ha)
variable (r : ℝ) [CompleteSpace E]
local notation "ℓ" => Reading.letter M r E s.x.width s.w.positive p D k
local notation "ℓ₀" => Reading.letter M r E s.y.width s.w.positive p D k
local notation "π₀" => Draw.registration s.x s.y s.w s.a

def recorded (s : Step M E U n b ha k c D B p δ R Z H L C) (r : ℝ)
    (v : Body (n*b) ha (Carrier.Common E)) :=
  Interpret.placed s.x s.y s.a s.q s.m s.he v
    (Reading.letter M r E s.x.width s.w.positive p D k)

omit [CompleteSpace E] in
include h in
theorem reflected_letter (v : Body (n*b) ha (W₀)) (hv : Valid s v)
    (hv' : Valid s ((R₁) v)) {j : Cluster (n*b)} (hj : j ∈ Draw.domain n b ha) :
    recorded s r ((R₁) v) (label j) = Convolution.reversal M r (recorded s r v j) := by
  unfold recorded
  rw [Reading.placed_at s.x s.y s.a r s.q s.m s.he,
    Reading.placed_at s.x s.y s.a r s.q s.m s.he,
    Reading.assigned_at s.x s.y s.a s.q s.m s.he,
    Reading.assigned_at s.x s.y s.a s.q s.m s.he,side,payload]
  simp only [map_smul,branch h r v hv hv' (Draw.member.mp hj)]

include h in
theorem reflected_result (v : Body (n*b) ha (W₀)) (hv : Valid s v)
    (hv' : Valid s ((R₁) v)) (i : Finset (Cell n)) :
    (π₀).result (recorded s r ((R₁) v)) (mirror i) =
      Convolution.reversal M r ((π₀).result (recorded s r v) i) := by
  have eq (x : Body (n*b) ha (W₀)) (j : Finset (Cell n)) :=
    Terms.result_sum (d := inferInstanceAs (DecidableEq (Cell n)))
      s.combine (recorded s r x) j
  exact (eq _ _).trans ((sum_image s.a s.w.positive h.anchors (recorded s r v)
    (recorded s r ((R₁) v)) (Convolution.reversal M r) i
    (fun _ hj => reflected_letter h r v hv hv' hj)).trans
      (congrArg (Convolution.reversal M r) (eq v i).symm))

structure Admits (s : Step M E U n b ha k c D B p δ R Z H L C)
    (v : Body (n*b) ha (Carrier.Common E)) : Prop where
  original : Valid s v
  point : ∀ i : Cell (n*b), Carried (Reading.near M n {i})
    (Spherical.Projection.Carrier.total
      (s.w.point i ((s.x.axis s.m s.he).image v (.inl {i}))))
  parent : ∀ j ∈ Draw.domain n b ha,
    Carried (M.Valid Cell.center (1/(n:ℝ)) (Draw.site s.a s.w.positive j))
      (Spherical.Projection.Carrier.total (s.q.assigned s.x s.y s.a s.m s.he v j))

theorem after (hA : 3*M.radius ≤ A) {v : Body (n*b) ha (W₀)} (hv : Admits s v)
    (hn : ‖v‖ ≤ R+R) {j : Finset (Cell n)} (hj : j ∈ active n A ha) :
    (π₀).result (recorded s r v) j =
      Reading.unscale M r s.y.width b p k j (Record.coordinate j (s.combine.transfer v)) := by
  refine (Reading.decode_at s.x s.y s.a r s.q s.m s.he v hA hn ?_ hv.parent hj).trans ?_
  · exact fun _ hd => Reading.assigned_near s.x s.y s.a s.q s.m s.he v hv.original hv.point hd
  exact Reading.first M r s.y s.w.positive p D k _ hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reflection
end
