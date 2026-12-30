module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Contour.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The observation experiment for a physical realization of the
lattice law. The frame is the one used by the exterior estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius Selection.Network.Mobius.Table
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace

open Axis.Purity.Insert (Grid Column)
open Axis.Purity (frame frame_local)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Detection
open UniqueCFT.Entropy.Pressure (heat)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Thermal.Dose.Transport.Physical.Mesh.Surface c hν g.raw g.vanishing g.limit hn
      g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le u hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le u hW) g.tends)))
    {N r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Observable}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))

local notation "H₀" => Hilbert hν (nested_le u hW) g.tends
local notation "P₀" => fiber d.heated I hI
local notation "C₀" => frame hν hW g.tends (realizes hν g.large hW g.speed d.heated I hI)

include hN in
theorem physical_planes :
    Planes C₀ N (value_embedding d.heated I hI) (heat d.space.clock) := by
  have he := Equator.Peak.Wall.Width.physical_evolution c hν g.raw g.vanishing g.limit hn
    g.large hW g.speed g.scale d.space d.speed d.stage d.heated I hI hN
  refine planes (S := motion d.stage d.heated I hI) (J := inversion d.speed)
    (l := scaling d.speed) he (Axis.Purity.Plate.scale_atTop g.tends hN) Current.bounded_twist ?_
  intro b hb r hr
  have h₁ := scale_ratio hN hr
  exact frame_local hν hW g.tends _ hb (scale_top g.tends hb h₁) h₁ le_rfl

def physical (K : Column g) (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b)) (hA : 0 < A)
    (hx : Mixing.Priced ↑u r X A) : Experiment u P₀ H₀ :=
  ofGrid g K hN (physical_planes g c hn hW d I hI hN) d.stage.heats hb hr hA hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
