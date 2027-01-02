module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Result

/-! Actual modular rows satisfy the two disk generator equations. The
only assumptions on the measured source are its exterior reading at
time zero and its orthogonal spatial symmetries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter Set Metric
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Speed)
open Thermal.Dose.Transport.Physical (scaling)
open Real (log)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {R : Spacing} {r t : ℝ}
    {x y : H}
local notation "B" => planeNet G.net (ball 0 1)
open Planar.Recovery.Plane (space)
open Selection.Letter.Packet.Field
variable {Q : FieldLaw 2} {Δ c : ℝ} {s : Radial.System Q Δ} {d : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s d j)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "C₀" => Mode.core s c
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
local notation "U₀" => unitary (standard u v)
open Rigid.Special.Axis.Dilation (Space)
open Thermal.Dose.Transport.Physical (inversion radial heats)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.Pressure (heat)
open Scalar (Test)
open Cayley (Far)
variable {V : ℝ → Motion H} (f : Space G T V)
    {W : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    (g : Scalar.Placement G j W d k)
local notation "A₀" => radial (inversion b) (scaling b) (heat f.clock)
open Pose (near)
variable {A : Test Q c → ℂ} {w : ℂ} {D : ℝ} {hD : 0 < D}
    {h : Supports u v b R r} {i : Fin 3} {a : ℝ} {y z : Source Q c}
open Stress.Insertion.Radial (Regular flow)
variable (q : Reading (planeNet G.net (ball 0 1)) G.vacuum (inversion b) (scaling b) (heat f.clock))
    (hR : 1 ≤ R.val) (hr : r ∈ Ioc (0:ℝ) 1)
    (hA : Mode.Action d j (ratio R hR) (radial (inversion b) (scaling b) (heat f.clock) (1/R.val)))
    (j₀ : Plane.Vertex.Joint Q) {l : Spacing}
local notation "Z₀" => row u v b h x
local notation "L₀" => value P u v b h x

open NonGaussian (betaChi)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

include q g hR hr hA j₀

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hx : Observer.Normal P A w (mul_pos hD R.property) (Z₀ 0))
    (hs : Frame.Fixed d A w D) :
    ∃ a : ℝ, ∃ ha : Regular a, Compare.Equations C₀ R ha
      (real P u v b h x) (imaginary P u v b h x) := by
  obtain ⟨m,hm⟩ := Stress.Insertion.Radial.exists_regular
  let l : Spacing := ⟨m,hm.radius.1⟩
  have hl : Regular l.val := hm
  refine ⟨_,Variation.regular hl,generated P u v b j₀
    (Conserved.Visibility.core s j₀ d hν hS hp hQ) ?_ ?_⟩
  · exact space_equation (hD := hD) P u v b f g q hR hr hA j₀ hx hs hl
  exact velocity P u v b f g q hR hr hA j₀ hl

theorem recover (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hx : Observer.Normal P A w (mul_pos hD R.property) (Z₀ 0))
    (hs : Frame.Fixed d A w D)
    (hl : l.val + 1 ≤ R.val)
    (hc : Column.Symmetric C₀ (real P u v b h x 0))
    (hm : Compare.Criterion s C₀ (real P u v b h x) (imaginary P u v b h x)) :
    ∃ T : Component Q Δ, T.vector ∈ C₀ ∧ T.Shear ∧
      ∀ t ∈ Compare.interval, real P u v b h x t = Port.column T 0 1 l R ∧
        imaginary P u v b h x t = 0 := by
  obtain ⟨a,ha,he⟩ := actual (hD := hD) P u v b f g q hR hr hA j₀ hν hS hp hQ hx hs
  exact Compare.from_tests s j₀ d hν hS hp hQ hl
    (fun t _ => inside P u v b h x t) hc hm ha he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
