module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Far.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Dilation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.WardTime
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical scalar and all remote tests share the same radial label.
Time is computed at half the distance using the tangent at the unit plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Equator.Peak.Wall (terminal)
open Equator.Peak.Wall.Width (Reading)
open scoped Topology InnerProductSpace
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Delete.Exterior (System)
open WallFilter.Cone (fall)
open UniqueCFT.Entropy.Pressure (heat)
open Critical.Interaction (Conformal)

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Z : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Z
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    (K : Column g) {X : ℕ → Observable}

local notation "J₀" => inversion d.speed
local notation "l₀" => scaling d.speed
local notation "p₀" => heat d.space.clock
local notation "C₀" => Axis.Purity.frame hν hW g.tends (realizes hν g.large hW g.speed d.heated I hI)
local notation "j₀" => value_embedding d.heated I hI
local notation "S₀" => motion d.stage d.heated I hI
local notation "H₀" => Hilbert hν (nested_le u hW) g.tends

open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Radial.Forecast (physical)

open Insertion (axisPoint)
local notation "jet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1

structure UnitLaw {g : Grid hν u t} (K : Column g) (hx : Scalar u t X) (A : Table u ν t X)
    {m : ℕ} (v : Fin m → Symbol) (D : ℝ) (z : Config 2 m) : Prop where
  time : charge (Probe.field K hx (Fin.cons none v) (Fin.cons 0 z)) (fun _ => QFTInfra.CFT.axis 2)
    (enlarge D) = fderiv ℝ (Probe.scalarValue A v z) 0 (QFTInfra.CFT.axis 2)
  scale : charge (Probe.field K hx (Fin.cons none v) (Fin.cons 0 z)) id (enlarge D) =
    3 * Probe.scalarValue A v z 0
  special : charge (Probe.field K hx (Fin.cons none v) (Fin.cons 0 z)) jet (enlarge D) = 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem unit_law (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) (A : Table u ν t X)
    {k : ℕ} {B₀ : ℝ} (hs : System C₀ S₀ (terminal ∘ t) k B₀)
    {m : ℕ} (v : Fin m → Symbol) {z : Config 2 m}
    {r : ℕ → ℕ} {b M : ℝ}
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/terminal (t i)) u (𝓝 b))
    (hM : 0 < M) (hX : Priced ↑u r X M)
    {D : ℝ} (hD : 32*b < D) (hR : 2^14*D < 1)
    {y : H₀} (h : Far.Match (Radial.Forecast.physical g c hn hW d I hI (Source.Flux.Pole.step g) K hb hr hM hX) K hx v A D z y) : UnitLaw K hx A v D z := by
  have he := Peak.Wall.Width.physical_evolution c hν g.raw g.vanishing g.limit hn g.large hW
    g.speed g.scale d.space d.speed d.stage d.heated I hI (M := terminal ∘ t) (Source.Flux.Pole.step g)
  obtain ⟨x,hl⟩ := hx.price.label he hs Current.bounded_twist
    (Peak.Wall.tendsto_terminal.comp g.tends)
  have hf := Angular.scalar_fall g c hn hW d I hI K hc hpos hP hx hl
  refine ⟨(h.flux (fun _ => QFTInfra.CFT.axis 2)).trans ?_, (h.flux id).trans ?_, (h.flux jet).trans ?_⟩
  · exact (Radial.Forecast.time_of_physical g c hn hW d I hI (Source.Flux.Pole.step g) K hc hpos
      hb hr hM hX D 1 hD hR y).unique h.slope
  · exact (Dilation.charge_scalar g c hn hW d I hI (Source.Flux.Pole.step g) K hc hpos
      hb hr hM hX hl D 1 hD hR y).trans (congrArg (3 * ·) h.value)
  · exact Source.Flux.zero_of_fall g c hn hW d I hI K hc hpos hb hr hM hX D 1 hD hR hl hf y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
