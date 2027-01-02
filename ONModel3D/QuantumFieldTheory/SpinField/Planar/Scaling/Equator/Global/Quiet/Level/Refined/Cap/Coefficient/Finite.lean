module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Index
import Mathlib.Tactic.Linarith

/-! An actual finite annular table and the two approximated principal readings give the signed numerical panel with the original relative gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Critical Critical.Interaction Filter Set Metric MeasureTheory
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Scalar (Test generated generators)
open Fast (vector)
open Loop.Ratio (radius)
open Refined.Dyadic (step)
open Cap.Window (innerForm outerForm)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {c Δ t T b δ i o δ' i₀ o₀ : ℝ}
    {p₁ : ℝ × ℝ} {w : ℂ} {e : Scalar.Law Q c Δ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
local notation "M₀" => Table.net G p₁
local notation "s₀" => Level.orbit p₁
local notation "κ" => Loop.Ratio.radius p₁
local notation "F₀" => Window.innerForm (Table.net G p₁) G.vacuum (Loop.Ratio.radius p₁)
    (Dyadic.step t) w b i₀ o₀
local notation "W₀" => Echo.amplitude j G.vacuum
    (Window.innerForm (Table.net G p₁) G.vacuum (Loop.Ratio.radius p₁)
    (Dyadic.step t) w b i₀ o₀)
variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j e hΔ hT x p₁ t)
    (hP : Pair (Table.net G p₁) (radius p₁) w b δ i₀ o₀)
    (ha : Select.Aligned (radius p₁) t (ball w b))

open UniqueCFT.Modular (Cyclic standard unitary)
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Entropy.Pressure (heat)
open Thermal.Dose.Transport.Physical (inversion scaling radial unitRadial)
open Selection.Letter.Packet.Field
open Scalar (Placement)
open Real (exp log)
attribute [local instance] InnerProductSpace.complexToReal
variable {k : Keeps Q Level.Even.Sign.antipode} {U : Motion H} {s : Radial.System Q Δ}
    (A : Cone.Physics G j e)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (P : Mode.Embedding s e j) (g : Placement G j U e k)
    (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c) (h : Plane.Vertex.Joint Q)
    {X : ℝ → H}
    (jX : Observer.Family P (Echo.amplitude j G.vacuum
      (Window.innerForm (Table.net G p₁) G.vacuum (Loop.Ratio.radius p₁)
        (Dyadic.step t) w b i₀ o₀)) (Level.orbit p₁ • w)
      (mul_pos r.record.sample.state.scale hP.target.positive) X)
    (charts : ∀ s > 0, Reservoir.Charts (placed (planeNet G.net) s) G.vacuum U
      (generated (generators j c)) (2*Δ))
local notation "D₁" => planeNet G.net (ball 0 1)
local notation "K₁" => generated (generators j c)
local notation "J₁" => inversion A.speed
local notation "L₁" => scaling A.speed
local notation "B₁" => heat A.spaceAction.clock
local notation "E₁" => standard u v
local notation "E₂" => standard (And.left A.reading.disk) (And.right A.reading.disk)
local notation "A₁" => radial (inversion A.speed) (scaling A.speed) (heat A.spaceAction.clock)
local notation "U₁" => unitRadial (inversion A.speed) (scaling A.speed) (heat A.spaceAction.clock)
local notation "T₁" => Observer.trajectory J₁ L₁ B₁ E₁ X
local notation "T₂" => Observer.trajectory J₁ L₁ B₁ E₂ X
local notation "V₁" => Coefficient.chart A.speed (s₀ • w) (s₀*b)
local notation "D₀" => s₀*b
local notation "h₀" => mul_pos r.record.sample.state.scale hP.target.positive
open Stress.Insertion.Radial (Primary primary_mem)
open Thermal.Dose.Transport.Physical (unit_mem)
open Twist.Assembly (Principal)
open Twist.Price (Actual)
variable {y C L t' R σ ε d : ℝ} {m n N : ℕ}
    {z : Primary (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ d}
local notation "Z₀" => P.map z.val
local notation "M₁" => planeNet G.net
local notation "Y₀" => Twist.Fan.radius y R
local notation "Q₀" => Twist.Assembly.radius y
local notation "U₀" => unitary (standard u v)
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "W₁" => common A.speed σ y C
local notation "D₂" => Twist.Sheet.normalize A.speed A.rotations σ y n
open Twist.Price (Projected Bounded)
open Twist.Fan (width relative)
open Twist.Sheet (breadth size)
open Ward.Compare (Label)
open Thermal.Dose.Transport.Physical (disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
variable {F : Twist.Book.Index n N → H → ℝ}
    (hz : z.val ∈ Mode.core s c) (h₁ : ‖z‖ ≤ 1) (hm : Label s m z)
    (hn₀ : 0 < n) (hw : Twist.Fan.width n 0 ≤ 1)
    (hs : |σ| = 1) (hC : 16*Twist.Sheet.size (Twist.Sheet.breadth n) ≤ C)
local notation "C₁" => Mode.core s c
local notation "p₀" => Twist.Assembly.Panel M₁ K₁
local notation "ℓ₀" => Twist.Sheet.breadth n
local notation "F₁" => F ∘ Sum.inl
open Twist.Book (Index)
open Twist.Log (Panel)
variable {a : Bool → ℂ}
local notation "B₀" => (fun j => target (T₁ Z₀) σ y d j)
local notation "P₀" => Twist.Assembly.Panel M₁ K₁ A.reading D₂ n N y d L
local notation "N₀" => 1/32

include hν hS hp hQ r h g hg hk hz h₁ hm hn₀ hw hs hC in
omit [TopologicalSpace.SeparableSpace H] in
theorem finite [(generated (generators j c)).HasOrthogonalProjection]
    (hC' : 512 ≤ C) (hL : 0 ≤ L) (hy : 0 < y)
    (hf : P₀ F)
    (he : ∀ l : Bool, ∃ x, Actual u v (F (.inl l) ∘ (W₁).symm) x ∧
      ‖⟪C^d • Z₀,x⟫_ℂ - a l‖ ≤ ε/2) :
    ∃ q, Panel n N ℓ₀ σ d m (1/32) L q ∧
      ‖q (.inl true) - q (.inl false) - (a true - a false)‖ ≤ ε := by
  have m₀ := r.record.sample.state
  have hf' := planar_panel A A.reading ((A.disk_net 1).trans (disk_eq G 1).symm) hf
  have hi := support A.spaceAction A.speed A.kinematics hs hy
    (show 64 ≤ C by linarith only [hC']) m₀.circles m₀.net
  refine panel (x := C^d • Z₀) u v (common_fixed A.spaceAction A.speed σ y C) hi hf.cancel ?_
  rintro (l | (i | ⟨l,i⟩))
  · exact he l
  · exact branch hν hS hp hQ r A u v P g hg hk h hz h₁ hm hn₀ hw hs hC
      (a := N) (i := i.val) hL (projected P u v d m (hf'.leaves i))
  have hr : 0 ≤ L * (relative N l.val)^((1:ℝ)/32) :=
    mul_nonneg hL (Real.rpow_nonneg (Twist.Fan.relative_mem _ _).1.le _)
  obtain ⟨x,hx,hz'⟩ := hf'.nodes l i
  exact branch hν hS hp hQ r A u v P g hg hk h hz h₁ hm hn₀ hw hs hC
    (a := l.val) (i := i.val) hr ⟨x,hx,(costs P h (A.action g hg _ _) hz').priced m⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
