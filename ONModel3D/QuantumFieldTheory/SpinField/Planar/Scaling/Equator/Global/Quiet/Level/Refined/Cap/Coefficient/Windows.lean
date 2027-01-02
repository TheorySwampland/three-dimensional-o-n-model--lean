module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Assembly.Physical
import Mathlib.Tactic.Linarith

/-! Extract the actual two principal readings and all angular windows from a single physical realization. The same magnetic sector is preserved by every terminal normalization. -/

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

include hν hS hp hQ hn r hP ha P g hg hk h jX charts in
theorem windows (d : ℝ) (m : ℕ) (hm : 1 ≤ d-m)
    (z : Primary G₀ Δ d) (hz : z.val ∈ Mode.core s c) (h₁ : ‖z‖ ≤ 1)
    (hl : Ward.Compare.Label s m z) :
    Twist.Log.Windows (T₁ (P.map z.val)) d (Twist.Fan.factor d m) := by
  let : CompleteSpace K₁ := (show IsClosed (K₁ : Set H) from isClosed_closure).completeSpace_coe
  have hd : 0 < d := by linarith only [hm,Nat.cast_nonneg (α := ℝ) m]
  have hR := rotations hν hS hp hQ h s e
  have hV := Sector.normalized g A.spaceAction A.speed P hR (A.angle r P) A.translated
    A.scaled hk A.unit
  have hr := r.record.sample
  have h₀' := charts 1 one_pos
  rw [placed_one] at h₀'
  obtain ⟨n,hn',hw,L,hL,hf⟩ := Twist.Assembly.physical A.spaceAction A.speed A.kinematics
    A.stage A.heated A.reading A.source hr.state.circles A.source.unit A.exterior
    (A.disk_net 1) hd A.dilation_net
    (Read.Dyadic.detects hr.state.net hr.state.circles hr.slit) A.small hr.slit A.source.rigid h₀'
  refine series hν hS hp hQ hn r hP ha A u v P g hg hk h jX hz h₁ hl hn'
    (by linarith only [hw]) hd hL ?_
  intro N y σ l i o R hN hs hq ho hi
  exact hf hN hs hq ho hi (fun j _ =>
    ⟨(hV σ y n N j).direct,(hV σ y n N j).inverse⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
