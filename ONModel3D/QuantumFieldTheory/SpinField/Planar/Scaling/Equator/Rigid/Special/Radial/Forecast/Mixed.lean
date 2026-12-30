module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Support
import Mathlib.Tactic.Linarith

/-! The joint limit with an arbitrary test vector on the far plane.
On the dense backward trajectories it is the ordinary magnetic
observer mean. -/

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

namespace Experiment

variable {u : Ultrafilter ℕ} {P : Fiber}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Experiment u P H) {n : ℕ} {z : Config 2 n} {v : ℝ → H} {x : H}
    {B t a : ℝ} {Λ : Table →ₗ[ℝ] ℝ}

def mixed (t : ℝ) (μ : Fin n → Mark) (z : Config 2 n) : H →L[ℝ] ℝ :=
  weak (fine n) fun e => E.test t (array E.Δ E.W e μ z)

variable [CompleteSpace H] [CompleteSpace P.E]

theorem joint (hz : E.Clear t z) (μ : Fin n → Mark) :
    Reads (𝓝 z ×ˢ fine n)
      (fun q => E.test t (array E.Δ E.W q.2 μ q.1)) (E.mixed t μ z) := by
  obtain ⟨c,hc,h⟩ := E.test_array hz
  refine joint_of_dense (R := fun y e => E.test t (array E.Δ E.W e μ y))
    hc (h.mono fun _ hq => (hq μ).2) (E.dense t) ?_
  rintro y ⟨Λ,hΛ⟩
  exact ⟨_,(hΛ.view.joint μ hz.2.1).congr' (h.mono fun _ hq => hΛ.apply _ (hq μ).1)⟩

set_option maxHeartbeats 600000 in
theorem limit (hz : E.Clear t z) (μ : Fin n → Mark) :
    Reads (fine n) (fun e => E.test t (array E.Δ E.W e μ z)) (E.mixed t μ z) := by
  have hy : Tendsto (fun e => (z,e)) (fine n) (𝓝 z ×ˢ fine n) :=
    tendsto_const_nhds.prodMk tendsto_id
  intro x
  have ht := (E.joint hz μ x).comp hy
  simp only [Function.comp_def] at ht
  exact ht

variable {E} in
theorem Witness.mixed (h : E.Witness t x Λ) (hz : E.Clear t z) (μ : Fin n → Mark) :
    E.mixed t μ z x = mean Λ E.Δ E.W μ z := by
  obtain ⟨_,_,h₀⟩ := E.test_array hz
  have hy : Tendsto (fun e => (z,e)) (fine n) (𝓝 z ×ˢ fine n) :=
    tendsto_const_nhds.prodMk tendsto_id
  exact tendsto_nhds_unique (E.limit hz μ x)
    ((h.view.limit μ hz.2.1).congr' ((hy.eventually h₀).mono fun _ hq => h.apply _ (hq μ).1))

theorem continuousAt (hz : E.Clear t z) (μ : Fin n → Mark) (x : H) :
    ContinuousAt (fun y => E.mixed t μ y x) z := by
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hlim := (Metric.tendsto_nhds.mp (E.joint hz μ x) _ (half_pos hε)).curry
  filter_upwards [hlim,(E.clear_open t n).eventually_mem hz] with y hy hf
  exact lt_of_le_of_lt (le_of_tendsto ((E.limit hf μ x).dist tendsto_const_nhds)
    (hy.mono fun _ h => h.le)) (half_lt_self hε)

theorem bounded (hz : E.Clear t z) :
    ∃ B ≥ (0:ℝ), ∀ᶠ y in 𝓝 z, ∀ μ : Fin n → Mark, ‖E.mixed t μ y‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := E.test_array hz
  refine ⟨B,hB,?_⟩
  filter_upwards [h.curry,(E.clear_open t n).eventually_mem hz] with y hy hf μ
  exact (E.limit hf μ).norm hB (hy.mono fun _ he => (he μ).2)

theorem moving {ι : Type*} {f : Filter ι} {Z : ι → Config 2 n} {Y : ι → H}
    (hz : E.Clear t z) (μ : Fin n → Mark) (hZ : Tendsto Z f (𝓝 z))
    (hY : Tendsto Y f (𝓝 x)) :
    Tendsto (fun i => E.mixed t μ (Z i) (Y i)) f (𝓝 (E.mixed t μ z x)) := by
  obtain ⟨B,_,h⟩ := E.bounded hz
  have he := (tendsto_iff_norm_sub_tendsto_zero.mp hY).const_mul B
  rw [mul_zero] at he
  have ha : Tendsto (fun i => E.mixed t μ (Z i) (Y i) - E.mixed t μ (Z i) x) f (𝓝 0) := by
    refine squeeze_zero_norm' ?_ he
    filter_upwards [hZ.eventually h] with i hi
    rw [← map_sub]
    exact (E.mixed t μ (Z i)).le_of_opNorm_le (hi μ) _
  have hc := ha.add ((E.continuousAt hz μ x).tendsto.comp hZ)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using hc

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
