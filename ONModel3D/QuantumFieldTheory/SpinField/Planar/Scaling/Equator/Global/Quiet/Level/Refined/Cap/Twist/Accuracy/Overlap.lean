module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Accuracy.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Truncation.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Reality

/-! On a finite time interval both corrected vacuum rows have the same magnetic reading. The error has one contribution from the exterior probe and one from the finite annular refinement. -/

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
open Thermal.Dose.Transport.Physical (disc)
local notation "D₂" => A.algebra (disc 1)
local notation "M₁" => planeNet G.net
local notation "S₁" => Table.net G p₁ (ball w (b*ρ))
local notation "S₂" => Table.net G p₁ (ball w (b/ρ))
open Cap.Local (response)
open Smear (index)
variable {L C B₀ d D E : ℝ} {N l : ℕ} {z : H} {F : H → ℝ}
    {X₁ : ℕ → Row.self (A.algebra (disc 1))}
    {Y₁ : ℕ → Row.self (A.algebra (disc 1)).commutant}
    (hΩ : ‖G.vacuum‖ = 1)
    (hB : 0 ≤ B₀) (hd : 0 < d) (hN : (16:ℝ)*(1+d) ≤ N)
    (hpairs : ∀ n : ℕ, Filtered.Collar.Pair (M := A.algebra) A.reading (X₁ n) (Y₁ n) z
      (B₀*Cone.level n^d) (B₀*Cone.level n^(d-(N:ℝ))))
    (hz : z ∈ generated (generators j c)) (hfix : (inversion A.speed).act z = z)
local notation "f₋" => Truncation.F M₀ G.vacuum w b i o F
local notation "f₊" => Truncation.J M₀ G.vacuum w b i o F
local notation "ε₀" => error C B₀ D E d Truncation.level L
local notation "N₀" => index d L
local notation "ρ₀" => Truncation.radius L

variable [(generated (generators j c)).HasOrthogonalProjection]

include hν hS hp hQ hn r hP ha u v g hg hk h jX hΩ hB hd hN hpairs hz hfix in
theorem overlap
    (hc : Truncation.Accurate G x s₀ κ t w b l L i o F (exp (D*L+E)) K₁
      (C*(1/2:ℝ)^Truncation.level L)) :
    Central.Interval A.algebra G.vacuum E₂ (T₂ z) (X₁ N₀) (Y₁ N₀) L (exp (D*L+E)) 31 ε₀ := by
  have m := hc.data
  have hs := r.record.sample.state.scale
  have hf := A.frame g (s₀ • w) h₀
  have hr := m.range
  obtain ⟨h₁,h₂,h₃,h₄⟩ := positions (hP := hP) A hs hf hr.1
  obtain ⟨y₁,z₁,W₁,a₁⟩ := hc.rear
  obtain ⟨y₂,z₂,W₂,a₂⟩ := hc.front
  have e₁ := match_rear hν hS hp hQ hn r hP ha A u v P g hg hk jX hr m.pair a₁.reads h₁
  have e₂ := match_front hν hS hp hQ hn r hP ha A u v P g hg hk jX hr m.pair a₂.reads h₂
  have hreal := A.real_row hν hS hp hQ hn r hP ha u v P g hg hk jX ρ₀ hr
  have ht (τ : ℝ) (hτ : τ ∈ Icc (-L) L) :=
    probe P g h A.spaceAction A.speed A.disk_net A.stage A.reading hΩ
      hB hd hN hpairs m.positive hτ hr m.square (A.action g hg _ _)
        (A.compatible P g hg h jX) hreal hz hfix
  refine Truncation.interval hf.fixed A.disk_net (fun _ hR => position (hP := hP) A hs hf hR) m ?_ ?_
  · intro τ hτ
    obtain ⟨ξ,hξ,hα,hh,_,_,hpair,_,hq⟩ := ht τ hτ
    exact rear (U := V₁) hr.1 hpair (hf.acts _ hr.1).fixed h₃
      a₁.response e₁ hξ hα a₁.bound a₁.small hh hq
  intro τ hτ
  obtain ⟨ξ,hξ,hα,hh,_,_,hpair,hq,_⟩ := ht τ hτ
  exact front (U := V₁) hr.1 hpair (hf.acts _ (inv_pos.mpr hr.1)).fixed h₄
    a₂.response e₂ hξ hα a₂.bound a₂.small hh hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Accuracy
end
