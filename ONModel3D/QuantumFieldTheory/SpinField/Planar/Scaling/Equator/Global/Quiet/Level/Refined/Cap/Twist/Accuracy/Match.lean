module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Keep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Reality.Result

/-! The two corrected annular rows give the same magnetic vector after their respective transports. In particular the complementary reading is compared by the real structure on the actual field. -/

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
open UniqueCFT.Geometry.Wedge (conjugate)
open scoped ComplexConjugate
variable {ρ : ℝ} {y : H} {B : VonNeumannAlgebra H}
    {a : Cyclic B G.vacuum} {a' : Cyclic B.commutant G.vacuum} {Y : ℕ → Row.self B}
local notation "V₋" => (V₁) * L₁ (log ρ)
local notation "V₊" => (V₁) * L₁ (log ρ⁻¹)
local notation "F₁" => Window.innerForm M₀ G.vacuum κ (step t) w b i o
local notation "F₂" => Window.outerForm M₀ G.vacuum κ (step t) w b i o

variable [(generated (generators j c)).HasOrthogonalProjection]

include hν hS hp hQ hn r hP ha g hg hk u v jX

theorem match_front (hρ : ρ ∈ Ioo (0:ℝ) 1)
    (hcut : Pair M₀ κ w b δ' i o)
    (hy : Signal.Represents a a' K₁ F₁ y Y) (he : conjugate (V₊) D₁ = B) :
    (K₁).starProjection ((V₊).symm y) = X ρ := by
  have hz := Frame.read_direct P g hg hk (Arc.one hν hS hp hQ hn e hΔ)
    (Cone.Physics.sector g) u v (A.frame g (s₀ • w) h₀) hρ.1 hy he
    (same hν hS hp hQ hn r hP ha hcut)
  exact hz.unique g (jX ρ hρ)

theorem match_rear (hρ : ρ ∈ Ioo (0:ℝ) 1)
    (hcut : Pair M₀ κ w b δ' i o)
    (hy : Signal.Represents a a' K₁ F₂ y Y) (he : conjugate (V₋) D₁ = B.commutant) :
    (K₁).starProjection ((V₋).symm y) = X ρ := by
  have hreal (f : Test Q c) : conj (W₀ f) = W₀ f :=
    (Stabilizer.reality A.vacuum_real r f (p₀ := w) (b₀ := b) (i := i₀) (o := o₀)).symm
  have hz := Frame.read_opposite P g hg hk (Arc.one hν hS hp hQ hn e hΔ)
    (Cone.Physics.sector g) u v (A.frame g (s₀ • w) h₀) hρ.1 hy he
    (reverse hν hS hp hQ hn r hP ha A.source A.dilation_net hcut)
    hreal r.record.sample.state.net r.record.sample.state.circles A.time_real r.mirror
  exact hz.unique g (jX ρ hρ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
