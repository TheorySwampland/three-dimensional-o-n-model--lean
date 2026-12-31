module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Collapse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Match the jump on one plate to the real empty-history
functional. The incoming reading is evolved first to the test
radius and then to the height of the slit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin Hilbert nested_le)
open Axis.Purity.Insert (Grid Column germ)
open Planar.Recovery.Plane.Cone.Physical (translation)
open Planar.Recovery.Plane (Realization)
open Planar.Stress.Fixed (Observable)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Planar.Stress.WardFlux.Single (Killing)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Flux (charge enlarge)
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
local notation "H" => Hilbert hν (nested_le u hW) g.tends

variable (K : Column g) (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hM : 0 < M) (hX : Priced ↑u r X M)

local notation "E" => Forecast.physical g c hn hW d I hI hN K hb hr hM hX

local notation "G₀" => Planar.Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn
  g.large hW g.speed g.scale
local notation "U₀" => Radial.time (travel (translation hν hW g.tends))

local notation "η" => (Fin.elim0 : Fin 0 → Mark)

set_option maxHeartbeats 1000000 in
theorem identify (hpos : ∀ i, 0 < N i) (hD : 32*b < D) (hR : 2^14*D < R)
    (ha : 0 < a) (ha' : 40*a < s/100) (hs : s = R+R/2)
    {V : Point 2 → Point 2} (hV : ContDiff ℝ ∞ V) (hk : Killing V) (hlim : Vanishing V)
    {A : H →L[ℂ] H} (hA : A ∈ smooth U₀ ((G₀).net.alg (near a)))
    {Z : H} (hz : ∀ y ∈ orbit U₀, (∫ z : ℂ, plateAt s z • Trace.weight V s
      (Trace.jump (germ hW K) y A Ω) z) = ⟪y,Z⟫_ℂ) :
    charge ((E).response R η 0 ((E).p (R/2) (A Ω))) V (enlarge D) =
      (E).mixed R η 0 ((E).p (R/2) Z) := by
  have h₀ : 256*b < R := by linarith only [hb,hD,hR]
  have h₁ : 0 < R/2 := by linarith only [h₀,hb]
  have h₂ : 0 < s-R/2 := by linarith only [h₁,hs]
  obtain ⟨x,hx,hy⟩ := (E).planes.reads hb hr hM hX (by linarith only [h₀,hb] : 32*b ≤ R/2)
  have hw := hy s (by linarith only [h₂])
  have he := collapse g c hn hW d I hI hN K hb hr hM hX hpos hD hR ha ha' hs hV hk hlim hx hw hA
  have ho := (Forecast.physical_clock g c hn hW d).regular _ h₂ x
  rw [hz _ ho] at he
  have h₃ := hy R (by linarith only [h₁])
  have hi := congrArg Complex.re he
  change ((E).outerCharge R D V ((E).p (R/2) (A Ω))).re =
    (⟪(E).p (s-R/2) x,Z⟫_ℂ).re at hi
  rw [(E).outer_re hD hR hV.continuous] at hi
  rw [(E).empty h₀ η 0 h₃,(E).heats.symmetric _ h₁.le,
    ← (E).heats.add _ _ h₁.le (by linarith only [h₁] : 0 ≤ R-R/2),
    show R/2+(R-R/2) = s-R/2 by linarith only [hs]]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
