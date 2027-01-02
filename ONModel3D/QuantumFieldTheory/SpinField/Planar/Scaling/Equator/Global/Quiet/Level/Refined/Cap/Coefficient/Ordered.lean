module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Finite
import Mathlib.Tactic.Linarith

/-! Fix one sufficiently fine common mesh. The two principal approximations and all local prices then hold simultaneously, so exact exterior cancellation gives the panel. -/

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
variable [(generated (generators j c)).HasOrthogonalProjection]
    (q : ∀ l : Bool, Cuts G (Level.orbit p₁) (Loop.Ratio.radius p₁) w b
      (Twist.Assembly.radius y l) y)
    (a : ∀ l : Bool, Cyclic (planeNet G.net (ball 0 (Twist.Assembly.radius y l/(q l).r))) G.vacuum)
    (a' : ∀ l : Bool, Cyclic (planeNet G.net (ball 0 (Twist.Assembly.radius y l/(q l).r))).commutant G.vacuum)

include hν hS hp hQ hn r hP ha P g hg hk h jX hz hs in
theorem root_at (hy : y ∈ Ioc (0:ℝ) 1) (hC' : 512 ≤ C) (l : Bool)
    {f : ℕ → H → ℝ} {Y : ℕ → H} {x₀ : H}
    (ht : t' ∈ Ioo (1:ℝ) 2)
    (he : Principal M₁ G.vacuum K₁ κ t' (Q₀ l)
      ((q l).α*(q l).i) ((q l).α*(q l).o) (a l) (a' l) f Y x₀)
    (hx : U₀ (-(elapsed σ y (length l))) Z₀ ∈ range (A₁ (q l).r))
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ x, Actual u v (f i ∘ (W₁).symm) x ∧
      ‖⟪C^d • Z₀,x⟫_ℂ - target (T₁ Z₀) σ y d l‖ ≤ ε := by
  have hh := root hν hS hp hQ hn r hP ha A u v P g hg hk h jX
    (F := f) (Y := Y) (z₀ := x₀) (z := z) (t' := t') (ε := ε) hs hy (length_mem l) hC'
  rw [radial_size y l] at hh
  exact hh (q l) ht he hz hx hε

include hν hS hp hQ hn r hP ha P g hg hk h jX hz h₁ hm hn₀ hw hs hC in
theorem ordered (hy : y ∈ Ioc (0:ℝ) 1) (hC' : 512 ≤ C) (hL : 0 ≤ L)
    (hx : ∀ l : Bool, U₀ (-(elapsed σ y (length l))) Z₀ ∈ range (A₁ (q l).r))
    (ht : Twist.Assembly.Table M₁ K₁ A.reading D₂ n N y d L κ
      (fun l => (q l).α*(q l).i) (fun l => (q l).α*(q l).o) (fun l => Q₀ l/(q l).r) a a')
    (hε : 0 < ε) :
    ∃ v, Twist.Log.Panel n N ℓ₀ σ d m (1/32) L v ∧
      ‖v (.inl true) - v (.inl false) - (target (T₁ Z₀) σ y d true -
        target (T₁ Z₀) σ y d false)‖ ≤ ε := by
  obtain ⟨t',ht',f,Y,x₀,he,hf⟩ := ht
  have hh (l : Bool) := root_at hν hS hp hQ hn r hP ha A u v P g hg hk h jX
    hz hs q a a' hy hC' l ht' (he l) (hx l) (half_pos hε)
  obtain ⟨i,hi,hf₀,hf₁⟩ := (hf.and ((hh false).and (hh true))).exists
  refine finite hν hS hp hQ r A u v P g hg hk h hz h₁ hm hn₀ hw hs hC hC' hL hy.1 hi ?_
    (a := target (T₁ Z₀) σ y d)
  intro l
  cases l
  · exact hf₀
  exact hf₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
