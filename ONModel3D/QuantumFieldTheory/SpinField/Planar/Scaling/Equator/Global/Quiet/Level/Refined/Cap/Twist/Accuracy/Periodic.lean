module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Periodic

/-! Apply the Gaussian strip continuation to the physical vacuum row. The annular mesh is chosen once for the full interval, and no global bound on the unprojected rows is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy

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

include hν hS hp hQ hn r hP ha u v g hg hk h jX charts

theorem real_periodic {d : ℝ} (hd : 0 < d) (z : H) (hz : z ∈ K₁)
    (hfix : (J₁).act z = z) (he : U₁ z = exp (-d) • z)
    (hm : Moderate (T₂ z)) : Observer.Periodic (T₂ z) := by
  let : CompleteSpace K₁ := (show IsClosed (K₁ : Set H) from isClosed_closure).completeSpace_coe
  have m := r.record.sample
  have hc := charts _ m.state.scale
  obtain ⟨N,hN⟩ := exists_nat_ge (16*(1+d))
  obtain ⟨B,hB,X₁,Y₁,hpairs⟩ := Cone.Probe.source A.stage A.reading A.heated hd hfix he N
  obtain ⟨l,_,D,E,C,_,_,_,hl⟩ := Truncation.accurate hc m.state m.slit m.unit
    m.ordinary m.step hP.target ha A.source A.dilation_net
  refine Central.periodic A.stage A.heated A.reading A.spaceAction A.speed A.disk_net hc.vacuum
    hd he hB hN hpairs hm ⟨D,E,31,_,limit Truncation.tends hd C B D E,?_⟩
  filter_upwards [hl] with L hL
  obtain ⟨i,o,f,hd'⟩ := hL
  exact overlap hν hS hp hQ hn r hP ha A u v P g hg hk h jX hc.vacuum
    hB hd hN hpairs hz hfix hd'

theorem periodic (d : ℝ) (hd : 0 < d) (z : H) (hz : z ∈ K₁)
    (he : U₁ z = exp (-d) • z) (hm : Moderate (T₁ z)) : Observer.Periodic (T₁ z) :=
  Cone.Physics.from_real hν hS hp hQ hn r hP ha A u v P g hg hk h jX
    (charts 1 one_pos).vacuum hd (real_periodic hν hS hp hQ hn r hP ha A u v P g hg hk h jX charts hd)
    z hz he hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
