module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Scale.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Shear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The special field gives the negative translated generator.
The annular approximation then removes the auxiliary locality
restriction and closes the charged experiment. -/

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

variable (K : Column g) (hc : Conformal (Equator.Magnetic.kernel g.Q) K.Δ)
    (hpos : ∀ i, 0 < N i)

include hc hpos

open Thermal.Exclusion.Delete.Exterior.Shell.Flow (velocity_smooth killing)

set_option maxHeartbeats 1200000 in
theorem local_of_physical : LocalCharge g c hn hW d I hI hN K := by
  intro r b A X hb hr hA hx D R hD hR
  have hp : 0 < R := by linarith only [hb,hD,hR]
  let q := R/10000
  have hq : 0 < q := by unfold q; positivity
  have he : 40*q < (R+R/2)/100 := by unfold q; linarith only [hp]
  refine ⟨q,hq,?_⟩
  intro B hB
  have ht := hB.direct (physical_region g c hn hW d)
  have hf := Panel.identify g c hn hW d I hI hN K hb hr hA hx hpos hD hR hq he rfl
    (velocity_smooth 1) (killing 1) (fun _ h => h.limit 1) ht
    (fun y hy => Trace.weight_special c hn hW d K hc hq (by positivity : 0 < 16/q)
      (by linarith only [hp,he] : 2*q ≤ R+R/2) hB hy (R+R/2))
  rw [map_neg,map_neg] at hf
  exact eq_neg_iff_add_eq_zero.mp hf

theorem generator_of_physical
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hx : Mixing.Priced ↑u r X A) (D R : ℝ)
    (hD : 32*b < D) (hR : 2^14*D < R) :
    (physical g c hn hW d I hI hN K hb hr hA hx).GeneratorLaw R D := by
  obtain ⟨q,hq,hl⟩ := local_of_physical g c hn hW d I hI hN K hc hpos hb hr hA hx D R hD hR
  exact (physical g c hn hW d I hI hN K hb hr hA hx).generator_of_annular
    (physical_region g c hn hW d) (physical_tempered g c hn hW d) hD hR hq hl

theorem charged_of_physical : Charged g c hn hW d I hI hN K := by
  refine charged_of_generator g c hn hW d I hI hN K ?_
  intro r b A X hb hr hA hx D R hD hR
  exact generator_of_physical g c hn hW d I hI hN K hc hpos hb hr hA hx D R hD hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
