module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Roots
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Criterion
import Mathlib.Tactic.Positivity

/-! Each branch of the finite table has a primary reading at the same enclosing disk. Terminal rows only need magnetic testing, while an internal row uses the energy bound. -/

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

omit [TopologicalSpace.SeparableSpace H] in
theorem planar_panel {B : VonNeumannAlgebra H}
    (q : Reading B G.vacuum J₁ L₁ B₁) (he : B = D₁)
    (hf : p₀ q D₂ n N y d L F) : p₀ A.unit D₂ n N y d L F := by
  subst B
  exact hf

include hν hS hp hQ h in
omit [TopologicalSpace.SeparableSpace H] in
theorem rotations (s : Radial.System Q Δ) (e : Scalar.Law Q c Δ) :
    Ward.Spin.Rotations (Mode.core s c) := by
  rw [Conserved.Visibility.core s h e hν hS hp hQ]
  exact fun _ hB _ hx => Conserved.Visibility.spatial_mem s hB hx

include hν hS hp hQ r h g hg hk hz h₁ hm hn₀ hw hs hC in
omit [TopologicalSpace.SeparableSpace H] in
theorem branch {a i : ℕ} {f : H → ℝ} (hL : 0 ≤ L)
    (hf : ∃ x, Actual u v (f ∘ (D₂ a i).symm) x ∧ Priced P d m L x) :
    ∃ x, Actual u v (f ∘ (W₁).symm) x ∧
      ‖⟪C^d • Z₀,x⟫_ℂ‖ ≤ Twist.Log.payment ℓ₀ σ d m (Twist.Fan.width n a) L := by
  have ha : Twist.Fan.width n a ∈ Ioc (0:ℝ) 1 :=
    ⟨Twist.Fan.positive hn₀ a,(Twist.Fan.narrower hn₀ a).trans hw⟩
  have hR := rotations hν hS hp hQ h s e
  obtain ⟨x,hx,hh⟩ := local_row P h hν hS hp hQ g hg hk u v A.spaceAction A.speed A.kinematics
    hR (A.angle r P) hs ha hC (fun _ hr => A.zero hr) hL m hf
  exact ⟨x,hx,hh z hz h₁ hm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
