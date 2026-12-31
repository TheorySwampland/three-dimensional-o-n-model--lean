module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Balance.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The measured magnetic exponent fixes the chart parameter and the
axial reading fixes the vacuum coefficient for every pair of scalar positions. -/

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

local notation "δ" => 3 - Equator.Law.dimension g.p g.Q



theorem turn (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) (A : Table u ν t X)
    {k : ℕ} {B₀ : ℝ} (hs : System C₀ S₀ (terminal ∘ t) k B₀)
    (p : Point 2) :
    Cloud.Paired A δ (Equator.Quiet.Sphere.turn p) (Equator.Quiet.Sphere.factor p) := by
  rw [Equator.Law.dimension_eq hν g.raw g.probe g.cluster K.scales]
  exact Full.turn hP (full g c hn hW d I hI K hc hpos hP hx A hs) p

theorem mapped (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) (A : Table u ν t X)
    {k : ℕ} {B₀ : ℝ} (hs : System C₀ S₀ (terminal ∘ t) k B₀)
    (τ : ℝ) {s : ℝ} (hs' : 0 < s) (x : Point 2) (a : ℝ) :
    Cloud.Paired A δ (Source.Motion.mapped τ s x a) (Source.Motion.multiplier τ s x a) := by
  rw [Equator.Law.dimension_eq hν g.raw g.probe g.cluster K.scales]
  exact Full.mapped hP (full g c hn hW d I hI K hc hpos hP hx A hs) τ hs' x a

theorem pair (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < terminal (t i)) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (hx : Scalar u t X) (A : Table u ν t X)
    {k : ℕ} {B₀ : ℝ} (hs : System C₀ S₀ (terminal ∘ t) k B₀)
    {U : ℝ} (hU : AxialLaw u ν (terminal ∘ t) X U)
    (x y : Point 2) (h : x ≠ y) :
    A.H 2 ![none,none] ![x,y] = vacuum U (y-x) :=
  vacuum_pair A hx g.tends hν hU
    (Full.special _ hP (full g c hn hW d I hI K hc hpos hP hx A hs)) h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Balance
end
