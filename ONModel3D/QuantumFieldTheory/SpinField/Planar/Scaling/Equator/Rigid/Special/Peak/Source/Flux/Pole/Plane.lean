module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the test plane fixed and change only the scale at which
the same scalar is priced. Each comparison uses a single remote
reading on the annulus between the two cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open Stress.Fixed (Observable IsScalarProbe)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box Samples)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Stress.WardFlux (specialField special_smooth)
open Stress.WardFlux.Single (Killing)
open Radial.Vertical (tensor)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Thermal.Dose.Transport.Physical (Heats)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Radial.Forecast (Planes ofGrid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t) (K : Column g)
    {P : Fiber} [CompleteSpace P.E] {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {J : Conjugation H}
    {l : Flow (Motion H)} {N r q : ℕ → ℕ} {b A B v : ℝ} {X Y : ℕ → Observable}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))
    (hplanes : Planes C N j p) (hh : Heats J l p)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hX : Priced ↑u r X A)

local notation "E₀" => ofGrid g K hN hplanes hh hb hr hA hX

set_option maxHeartbeats 1200000 in
theorem plane (hP : g.Q ∈ primaryLaws ν g.F g.p) (hx : PowerPrice u N X 3)
    (hs : ∀ᶠ i in u, WallFilter.Scalar (X i)) (D R : ℝ) (hD : 32*b < D) (hR : 2^14*D < R)
    {y : H} (hy : Reading C N j Y R y) (hv : 0 < v)
    (hp : Tendsto (fun i => (q i:ℝ)/N i) u (𝓝 v)) (hprice : Priced ↑u q Y B)
    (hsmall : 32*v ≤ R) (hY : ∀ᶠ i in u, IsScalarProbe (Y i)) (k : Fin 3) :
    charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y)
      (fun z => specialField z k) (enlarge D) = 0 := by
  have h₁ : 0 < R := by linarith only [hv,hsmall]
  have h₂ : 0 < D := by linarith only [hD,hb]
  let W : Box u g.a := reflect E₀ h₁ hv hp hprice
  have hW : 10*W.size + 2*D < ‖W.point‖ := by
    change 10*v + 2*D < ‖Insertion.axisPoint R‖
    rw [Insertion.axisPoint,Pi.norm_single,Real.norm_of_nonneg (by positivity)]
    linarith only [hR,hsmall,h₂]
  obtain ⟨M,hM,hm⟩ := hx
  refine wall_zero (K := K) (k := k) hP hM h₂ hW (reflect_scalar E₀ h₁ hv hp hprice hY) ?_
  filter_upwards [Ioo_mem_nhdsGT h₂] with d hd
  have h₃ : 0 < d/64 := by linarith only [hd.1]
  let F := ofGrid g K hN hplanes hh h₃ (radius_limit hplanes.top h₃)
    (by positivity : 0 < M/(d/64)^3) (hm _ h₃)
  have hc : 10*(2*F.b + W.size) < ‖W.point‖ := by
    change 10*(2*(d/64) + W.size) < _
    linarith only [hd.2,hW,h₂]
  obtain ⟨Λ,hΛ,hS,_⟩ := Remote.pair F W hc hv
  refine ⟨Box.core F,Λ,rfl,rfl,rfl,?_,?_,hS,?_⟩
  · erw [Box.core_placed F]
    exact hs
  · refine ⟨2*(d/64),by positivity,?_⟩
    erw [Box.core_placed F]
    exact hΛ
  exact (remote_charge E₀ h₁ hv hp hprice hsmall hy (Λ := Λ) hΛ hD hR _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
