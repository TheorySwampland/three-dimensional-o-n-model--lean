module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The constant time field has only a normal component.
Its two-plate jump gives the time derivative on the full
experimental Hilbert space by graph approximation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Conformal)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Planar.Stress.Fixed (Observable)
open Axis.Purity.Insert (Grid Column)
open Planar.Recovery.Plane (Realization)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Thermal.Exclusion.Detection
open scoped Topology InnerProductSpace

open Flux (charge enlarge)
open Planar.Stress.WardFlux.Single (Killing)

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
    {N r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Observable}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))

local notation "H₀" => Hilbert hν (nested_le u hW) g.tends

variable (K : Column g) (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < N i)

include hc hpos

variable (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hx : Mixing.Priced ↑u r X A)

local notation "E₀" => physical g c hn hW d I hI hN K hb hr hA hx

set_option maxHeartbeats 1200000 in
theorem time_of_physical (D R : ℝ) (hD : 32*b < D) (hR : 2^14*D < R) (z : H₀) :
    HasDerivAt (fun t => (E₀).mixed (R/2) (Fin.elim0 : Fin 0 → Mark) 0 ((E₀).p (R/2-t) z))
      (charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 z)
        (fun _ => QFTInfra.CFT.axis 2) (enlarge D)) 0 := by
  have hp : 0 < R := by linarith only [hb,hD,hR]
  let q := R/10000
  have hq : 0 < q := by unfold q; positivity
  have he : 40*q < (R+R/2)/100 := by unfold q; linarith only [hp]
  refine physical_time g c hn hW d I hI hN K hb hr hA hx hD hR hq ?_ z
  intro B hB
  have ht := hB.direct (physical_region g c hn hW d)
  have hk : Killing (fun _ => QFTInfra.CFT.axis 2) := by
    intro y
    exact ⟨0,fun i j => by simp [Planar.Stress.WardFlux.jac]⟩
  refine Panel.identify g c hn hW d I hI hN K hb hr hA hx hpos hD hR hq he rfl
    contDiff_const hk (fun _ h => Cylinder.time_limit h) ht ?_
  intro y hy
  simp only [Trace.weight_axis]
  exact Trace.time_plate hW c hn K hc d.kinematics d.disks d.rays d.space d.speed hq
    (by linarith only [hp,he]) ht hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
