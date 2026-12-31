module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Physical
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Scalar

/-! The temporal special charges of a primary and its forward
secant imply vanishing of the transverse rotation charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Selection.Network.Eliminate.Origin.Cap.Traction (Mark)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Stress.Fixed (Observable IsScalarProbe)
open Stress.WardFlux (specialField)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Equator.Peak.Wall (terminal)
open Equator.Peak.Wall.Width (Reading)
open Radial.Forecast (physical physical_planes)
open scoped Topology InnerProductSpace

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
    (K : Column g) {m r p : ℕ → ℕ} {b A v B : ℝ} {X Y : ℕ → Observable}

local notation "N₀" => terminal ∘ t
local notation "step₀" => Source.Flux.Pole.step g
local notation "K₀" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1

variable (hx : PowerPrice u (terminal ∘ t) X 3)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/terminal (t i)) u (𝓝 b))
    (hA : 0 < A) (hX : Priced ↑u r X A)

local notation "E₀" => Radial.Forecast.physical g c hn hW d I hI step₀ K hb hr hA hX

include hx in
set_option maxHeartbeats 2000000 in
theorem rotate (D R : ℝ) (hD : 32*b < D) (hR : 2^14*D < R)
    {y : Hilbert hν (nested_le u hW) g.tends}
    (hy : Reading (E₀).C (E₀).N (E₀).j Y R y)
    (hv : 0 < v) (hp : Tendsto (fun i => (p i:ℝ)/terminal (t i)) u (𝓝 v))
    (_hB : 0 < B) (hprice : Priced ↑u p Y B) (hsmall : 32*v ≤ R) (i : Fin 3) (hi : i ≠ 2)
    (hm : ∀ n, 0 < m n) (hm' : Tendsto (fun n => (m n:ℝ)/terminal (t n)) u (𝓝 0))
    (hz : PowerPrice u N₀ (Angular.secant N₀ m X i) 4)
    (hkx : ∀ y, charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y) K₀ (enlarge D) = 0)
    (hkz : ∀ {a : ℝ} {s : ℕ → ℕ} {M : ℝ} (ha : 0 < a)
      (hs : Tendsto (fun n => (s n:ℝ)/terminal (t n)) u (𝓝 a)) (hM : 0 < M)
      (hZ : Priced ↑u s (Angular.secant N₀ m X i) M), 32*a < D →
      ∀ y, charge ((Radial.Forecast.physical g c hn hW d I hI step₀ K ha hs hM hZ).response R
        (Fin.elim0 : Fin 0 → Mark) 0 y) K₀ (enlarge D) = 0) :
    charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y)
      (fun x => x 2 • Pi.single i 1 - x i • Pi.single 2 1) (enlarge D) = 0 := by
  refine plane g K step₀ (Radial.Forecast.physical_planes g c hn hW d I hI step₀)
    d.stage.heats hb hr hA hX hx hD hR hy hv hp hprice hsmall i hi hm hm' hz hkx hkz ?_
  intro h hh
  exact represented g hW (N := terminal ∘ t) (R := R) (Thermal.Dose.Transport.Physical.realizes hν g.large hW g.speed
    d.heated I hI) hi hh (hprice.mono fun _ h => h.1) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
