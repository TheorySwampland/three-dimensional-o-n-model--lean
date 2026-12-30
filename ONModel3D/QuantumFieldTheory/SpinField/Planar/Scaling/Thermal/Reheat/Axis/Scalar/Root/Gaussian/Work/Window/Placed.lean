module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Scale.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Rate

/-! Place steady windows on any reciprocal mesh at small fixed pitch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open Stress.Fixed.Construction.Mesh
open NonGaussian QFTInfra.Foundation
open Stress (position)
open Selection.Network.Eliminate.Origin.Cap.Traction (Room Steady side roots side_bounds position_norm smooth_bound)
open Equator.Trace.Source.Local.Report.External (Region Supported)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity probe)
open Selection.Observation.Estimate.Ward.Detector (point)
open Selection.Network.Eliminate.Origin.Cap.Law (Spread)

variable {m : ℕ} {f : Fin m → RealTest} {v : Fin m → Point 2} {P : Potential} {r D : ℝ}

/-- A fixed pitch is allowed before choosing the thermal row. -/
structure Placed (A ρ K h : ℝ) (n N : ℕ) {m : ℕ} (x : Fin m → Site)
    (v : Fin m → Point 2) (P : Potential) (R : Finset Site) : Prop where
  positive : 0 < N
  region : Region P (point (mesh n) ∘ x) v n (h * depth A h) R
  inside : R ⊆ box N
  marks : ∀ i, ‖point (mesh n) (x i)‖ ≤ (N:ℝ)/n
  support : Supported P ((N:ℝ)/n)
  spread : Spread ⌊ρ*n⌋₊ x R
  smooth : ∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (P i j) y‖ ≤ K

theorem placed {A K : ℝ} (h : Room f v P r D)
    (hK : ∀ i j q, q ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ q (P i j) y‖ ≤ K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ n : ℕ, 0 < n → ∀ x : Fin m → Site,
      (∀ i, position (mesh n) (x i) ∈ tsupport ⇑(f i)) →
      Placed A (min 1 (r/24)) K t n (side D n) x v P (Selection.Network.Eliminate.Origin.Cap.Traction.roots f r D n) := by
  classical
  have hw := (Response.Coarse.width_tends A).const_mul 101
  rw [mul_zero] at hw
  filter_upwards [hw.eventually_le_const h.radius,hw.eventually_le_const (show (0:ℝ) < 25 by norm_num)]
    with t h₁ h₂ n hn x hx
  have hr := h.radius
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let s := t * depth A t
  change 101 * s ≤ r at h₁
  change 101 * s ≤ 25 at h₂
  obtain ⟨hs,hs₁,_⟩ := side_bounds h.size hn
  have hρ : 24 * (⌊min 1 (r/24)*n⌋₊:ℝ) ≤ r*n := by
    have h₁ := Nat.floor_le (show 0 ≤ min 1 (r/24)*n by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 (r/24)) hn'.le
    linarith only [h₁,h₂]
  have hpos {a b : Site} (hd : r ≤ ‖position (mesh n) a - position (mesh n) b‖) :
      24 * (⌊min 1 (r/24)*n⌋₊:ℝ) ≤ ‖a - b‖ := by
    rw [position_norm hn,le_div_iff₀ hn'] at hd
    exact hρ.trans hd
  refine ⟨hs,⟨fun i p hp => h.flat i _ (hx i) p (hp.trans ?_),fun a ha i => ?_,
    fun a ha => h.outside hn (by linarith only [h₁,hr]) (by linarith only [h₂]) ha⟩,
    Finset.filter_subset _ _,fun i => ((h.marks i _ (hx i)).trans (by linarith only [h.size])).trans hs₁,
    fun i j y hy => h.support i j y (by linarith only [hs₁,hy]),⟨fun i j hij => hpos (h.apart i j hij _ (hx i) _ (hx j)),
      fun a ha i => ?_⟩,hK⟩
  · linarith only [h₁,hr]
  · exact h₁.trans_lt ((Finset.mem_filter.mp ha).2 i _ (hx i))
  refine hpos ?_
  rw [norm_sub_rev]
  exact ((Finset.mem_filter.mp ha).2 i _ (hx i)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work
end
