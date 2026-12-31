module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Realize the original response and both shifted responses by
stress tensors valid for all roundings on the same annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable)
open Stress (Tensor)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Thermal.Dose.Transport.Physical (Heats)
open Thermal.Exclusion.Detection.Mixing (Priced)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Equator.Peak.Wall.Width (Reading)
open Radial.Forecast (Planes ofGrid)
open Radial.Vertical (tensor)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t) (K : Column g)
    {P : Fiber} [CompleteSpace P.E] {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {J : Conjugation H}
    {l : Flow (Motion H)} {N r q m : ℕ → ℕ} {b A B v D R : ℝ}
    {X Y Z : ℕ → Observable} {y : H}
    (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) u (𝓝 1))
    (hplanes : Planes C N j p) (hh : Heats J l p)
    (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) u (𝓝 b))
    (hA : 0 < A) (hX : Priced ↑u r X A)

local notation "E₀" => ofGrid g K hN hplanes hh hb hr hA hX
local notation "K₀" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1

theorem record (W : Box u g.a) (hf : Far D W) (hw : 0 < W.size) (hd : 32*b < D)
    (hR : 2^14*D < R) (hy : Tested E₀ R W y) :
    ∃ T, Tracks K X W.placed T D ∧ ∀ V,
      charge T V (enlarge D) =
        charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y) V (enlarge D) := by
  obtain ⟨Λ,hΛ,hS,_⟩ := Remote.pair E₀ W (hf.separate hb hd) hw
  refine ⟨Radial.Vertical.tensor K Λ,?_,hy.charge_eq (by linarith only [hb,hd,hR]) hΛ hd hR⟩
  have hs : (Box.core E₀).placed = X := Box.core_placed E₀
  rw [← hs]
  refine tracks (B := 2*b) (hB := by positivity) K (Box.core E₀) W rfl hb hd hf ?_ hS
  exact Eq.mpr (congrArg (fun Z => Remote.Samples hν (E₀).mesh (Z * W.placed) u Λ) hs) hΛ

theorem original (hd : 32*b < D) (hR : 2^14*D < R)
    (hy : Reading C N j Y R y) (hv : 0 < v)
    (hp : Tendsto (fun n => (q n:ℝ)/N n) u (𝓝 v)) (hY : Priced ↑u q Y B)
    (hsmall : 32*v ≤ R) (hR₀ : 0 < R) :
    let W := Source.Flux.Pole.reflect E₀ hR₀ hv hp hY
    ∃ T, Tracks K X W.placed T D ∧ ∀ V,
      charge T V (enlarge D) =
        charge ((E₀).response R (Fin.elim0 : Fin 0 → Mark) 0 y) V (enlarge D) := by
  intro W
  have hf : Far D W := by
    change 10*v+8*D < ‖Insertion.axisPoint R‖
    rw [Insertion.axisPoint,Pi.norm_single,Real.norm_of_nonneg (by positivity)]
    linarith only [hsmall,hR,hb,hd]
  refine record g K hN hplanes hh hb hr hA hX W hf hv hd hR ⟨Y,hy,?_⟩
  have ht := (E₀).cut_ratio hR₀
  filter_upwards [hY,(Thermal.Exclusion.Delete.Exterior.time_order hplanes.top hp ht
    (by linarith only [hv,hsmall])).1] with n hn hs
  exact ⟨hn.1,Stress.Fixed.dependsOn_box_mono hs.le hn.2.1,
    Source.Flux.Pole.reflect_placed E₀ hR₀ hv hp hY n⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
