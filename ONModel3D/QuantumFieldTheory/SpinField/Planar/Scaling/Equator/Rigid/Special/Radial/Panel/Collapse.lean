module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Limit.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Read the same sequence of cap differences first by bounded
strong-star approximation and then by the time-zero jump. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le localNet)
open Axis.Purity.Insert (Grid Column germ)
open Planar.Recovery.Plane.Cone.Physical (translation)
open UniqueCFT.Entropy.Pressure (heat)
open Planar.Recovery.Plane (Realization)
open Planar.Stress.Fixed (Observable)
open Thermal.Dose.Transport.Physical
open Thermal.Exclusion.Detection.Mixing (Priced)
open Planar.Stress.WardFlux.Single (Killing)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Equator.Peak.Wall.Width (Reading)
open scoped Topology InnerProductSpace ContDiff

attribute [-instance] WithCStarModule.instCStarModuleComplex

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
    {N r : ℕ → ℕ} {a b M s D R : ℝ} {X : ℕ → Observable}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))

local notation "Ω" => origin hν (nested_le u hW) g.tends
local notation "A₀" => Axis.Purity.frame hν hW g.tends
  (realizes hν g.large hW g.speed d.heated I hI)
local notation "H" => Hilbert hν (nested_le u hW) g.tends
local notation "N₀" => localNet hν (nested_le u hW) g.tends

variable (K : Column g) (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hM : 0 < M) (hX : Priced ↑u r X M)

local notation "E" => Forecast.physical g c hn hW d I hI hN K hb hr hM hX

local notation "G₀" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn
  g.large hW g.speed g.scale
local notation "U₀" => Radial.time (travel (translation hν hW g.tends))
local notation "p₀" => heat d.space.clock

private theorem localized {A : H →L[ℂ] H}
    (hA : A ∈ smooth U₀ ((G₀).net.alg (near a))) : A ∈ N₀ (disc a) := by
  rw [disc_disk hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale,
    ← WallFilter.Plane.near_disk]
  exact (travel_shift _).time_group.mem_of_smooth hA

set_option maxHeartbeats 1200000 in
theorem collapse (hpos : ∀ i, 0 < N i) (hD : 32*b < D) (hR : 2^14*D < R)
    (ha : 0 < a) (ha' : 40*a < s/100) (hs : s = R+R/2)
    {V : Point 2 → Point 2} (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hlim : Vanishing V)
    {x : H} (hx : Reading A₀ N (E).j X (R/2) x)
    (hw : Reading A₀ N (E).j X s (p₀ (s-R/2) x))
    {A : H →L[ℂ] H} (hA : A ∈ smooth U₀ ((G₀).net.alg (near a))) :
    (E).outerCharge R D V (p₀ (R/2) (A Ω)) =
      ∫ z : ℂ, plateAt s z • Trace.weight V s (Trace.jump (germ hW K) (p₀ (s-R/2) x) A Ω) z := by
  have hp : 0 < s := by linarith only [hb,hD,hR,hs]
  have he : s = 3*(R/2) := by linarith only [hs]
  let L := ((E).outerCharge R D V).comp (p₀ (R/2))
  have ht := extend c hn hW d K hV.continuous hp he ha ha' x L
    (seed g c hn hW d I hI hN K hb hr hM hX hpos hD hR ha ha' hs hV hk hlim hx hw)
    (localized g hn hW hA)
  have h₀ : Tendsto (Cylinder.depth s) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨Cylinder.depth_limit s,.of_forall (Cylinder.depth_pos hp)⟩
  have ho := (Forecast.physical_clock g c hn hW d).regular (s-R/2)
    (by linarith only [hp,he]) x
  have hreg := regular hW K hV.continuous hp he (by positivity : 0 < s/50) le_rfl
    x (p₀ (s-R/2) x) A
  exact tendsto_nhds_unique ht
    ((cap_limit c hn hW d K hV.continuous hp he hA ho hreg.1 hreg.2).comp h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
