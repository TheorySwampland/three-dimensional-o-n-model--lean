module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.ApproxTime
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Physical

/-! On the physical realization the inverted heat is the opposite
heat. The same annulus approximation then serves the two Ward
identities on the experimental plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Selection.Network.Mobius.Table (place)
open Selection.Network.Eliminate.Origin.Cap
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Equator.Peak.Wall.Width (Reading)
open Planar.Stress.Fixed (Observable IsBoundedObservable prediction)
open scoped Topology InnerProductSpace


open Thermal.Exclusion.Delete.Exterior.Shell renaming velocity → shellVelocity
open Flux (charge enlarge)

open Axis.Purity.Insert (Grid Column)
open Axis.Purity (frame)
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


open Recovery.Plane.Cone.Physical (translation)

local notation "T₀" => translation hν hW g.tends
local notation "U₀" => Radial.time (travel T₀)


open WallFilter.Plane (Tempered inverse_zero)

local notation "G₀" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn
  g.large hW g.speed g.scale
local notation "L₀" => scaling d.speed
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le u hW) g.tends
local notation "J₀" => inversion d.speed
local notation "V₀" => inverse J₀ Θ L₀ 0

theorem physical_region : WallFilter.Plane.Region G₀ U₀ V₀ L₀ :=
  WallFilter.Plane.physical c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale d

theorem physical_tempered : Tempered U₀ V₀ L₀ J₀ (heat d.space.clock) := by
  refine ⟨(physical_region g c hn hW d).toRelations,d.stage.heats,physical_clock g c hn hW d,?_⟩
  intro s hs x
  rw [inverse_zero,inverse_zero,d.heated.real_keeps (d.stage.heat s hs),d.stage.commute_flip,
    (Θ).twice,(J₀).push_apply]

variable (K : Column g) (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hx : Mixing.Priced ↑u r X A) {q D R : ℝ}

local notation "E₀" => physical g c hn hW d I hI hN K hb hr hA hx

theorem physical_time (hD : 32*b < D) (hR : 2^14*D < R) (hq : 0 < q)
    (ht : (E₀).LocalTime G₀ U₀ V₀ R D q) (z : H₀) :
    HasDerivAt (fun t => (E₀).mixed (R/2) (Fin.elim0 : Fin 0 → Mark) 0 ((E₀).p (R/2-t) z))
      (charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 z)
        (fun _ => QFTInfra.CFT.axis 2) (enlarge D)) 0 :=
  (E₀).time_of_annular (physical_region g c hn hW d) (physical_tempered g c hn hW d)
    hD hR hq ht z

def LocalCharge : Prop :=
  ∀ {r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Observable}
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hx : Mixing.Priced ↑u r X A) (D R : ℝ),
    32*b < D → 2^14*D < R → ∃ q > (0:ℝ),
    (physical g c hn hW d I hI hN K hb hr hA hx).LocalGenerator G₀ U₀ V₀ R D q

theorem charged_of_local (h : LocalCharge g c hn hW d I hI hN K) :
    Charged g c hn hW d I hI hN K := by
  refine charged_of_generator g c hn hW d I hI hN K ?_
  intro r b A X hb hr hA hx D R hD hR
  obtain ⟨q,hq,hq'⟩ := h hb hr hA hx D R hD hR
  exact (physical g c hn hW d I hI hN K hb hr hA hx).generator_of_annular
    (physical_region g c hn hW d) (physical_tempered g c hn hW d) hD hR hq hq'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
