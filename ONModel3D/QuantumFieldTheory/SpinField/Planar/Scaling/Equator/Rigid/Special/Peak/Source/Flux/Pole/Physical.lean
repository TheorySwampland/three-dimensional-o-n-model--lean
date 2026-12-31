module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Physical

/-! The local special conformal charge of one cubic scalar
vanishes against every internally invariant plane test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux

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
    (K : Column g) {r p : ℕ → ℕ} {b A v B : ℝ} {X Y : ℕ → Observable}

include g in
theorem Pole.step :
    Tendsto (fun i => (((terminal ∘ t) i):ℝ)/Real.exp (t i)) u (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp (Real.tendsto_exp_atTop.comp g.tends)

variable (hP : g.Q ∈ primaryLaws ν g.F g.p) (hx : Mixed.Scalar u t X)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/terminal (t i)) u (𝓝 b))
    (hA : 0 < A) (hX : Priced ↑u r X A)

local notation "E₀" => Radial.Forecast.physical g c hn hW d I hI (Pole.step g) K hb hr hA hX

include hP hx in
set_option maxHeartbeats 1200000 in
theorem special (D R : ℝ) (hD : 32*b < D) (hR : 2^14*D < R)
    {y : Hilbert hν (nested_le u hW) g.tends}
    (hy : Reading (E₀).C (E₀).N (E₀).j Y R y)
    (hv : 0 < v) (hp : Tendsto (fun i => (p i:ℝ)/terminal (t i)) u (𝓝 v))
    (hprice : Priced ↑u p Y B) (hsmall : 32*v ≤ R)
    (hY : ∀ᶠ i in u, IsScalarProbe (Y i)) (k : Fin 3) :
    charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y)
      (fun z => specialField z k) (enlarge D) = 0 :=
  Pole.plane g K (Pole.step g) (Radial.Forecast.physical_planes g c hn hW d I hI (Pole.step g))
    d.stage.heats hb hr hA hX hP hx.price hx.symmetry D R hD hR hy hv hp hprice hsmall hY k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end
