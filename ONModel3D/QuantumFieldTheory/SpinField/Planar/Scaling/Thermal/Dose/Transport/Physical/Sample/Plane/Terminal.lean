module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Plane.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Propagation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The signed forecast of a small packet at a fixed height factors
through the terminal map. Its input pays the price of one inner cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample

open Filter MeasureTheory StatisticalMechanics
open Thermal.Exclusion
open Exclusion.Wall (vacuum)
open Exclusion.Detection
open Stress.Fixed (Observable IsBoundedObservable prediction)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

open Wall.Separation.Patch.Density (part part_nonneg part_cost)
open Selection.Threshold (Fiber)
open Mixing (borel borel_pow transition transition_bound)
open Positive.Cross (Frame Space wave)
open Thermal.Exclusion.Delete.Exterior (Motion System radius_limit time_order plate_limit)
open Stress.Fixed.Construction.Displacement (coord_le)

open Mixing (factor factor_pos distance)
open Mirror (Packet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Fiber} [CompleteSpace P.E]
    {u : Ultrafilter ℕ} {C : Frame P (u : Filter ℕ)} {G : Motion P}
    {n r : ℕ → ℕ} {X : ℕ → Observable} {J : ℕ} {B d e : ℝ}

theorem inner_scale (hu : (u : Filter ℕ) ≤ atTop) (h : Packet ν d n r X)
    {s : ℝ} (hs : 0 < s) {A : ℝ} (hA : ∀ᶠ i in atTop, prediction (X i) ⌊s*n i⌋₊ ≤ A) :
    ∀ᶠ i in u, IsBoundedObservable (exchange (X i)) ∧
      DependsOn (exchange (X i)) (box (⌊s*n i⌋₊-1) : Set Site) ∧
      prediction (exchange (X i)) ⌊s*n i⌋₊ ≤ A := by
  refine Filter.Eventually.filter_mono hu ?_
  filter_upwards [Mirror.scaled_support h.small hs,hA] with i hi hq
  rw [exchange_prediction]
  have h₂ := h.start i
  exact ⟨exchange_bounded (h.test i).scalar.bounded,exchange_support
    ((h.test i).support.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))),hq⟩

theorem terminal (hB : System C G n J B) (ht : Current.BoundedTwist)
    (hu : (u : Filter ℕ) ≤ atTop) (h : Packet ν d n r X)
    {s : ℝ} (hs : 0 < s) {A : ℝ} (ha : 0 < A)
    (hA : ∀ᶠ i in atTop, prediction (X i) ⌊s*n i⌋₊ ≤ A) :
    ∃ (x : P.E) (p : ℕ → ℕ), ‖x‖ ≤ B*A ∧
      Tendsto (fun i => (p i:ℝ)/n i) u (𝓝 (factor J*s)) ∧
      (∀ᶠ i in u, IsBoundedObservable (exchange (X i)) ∧
        DependsOn (exchange (X i)) (box (p i) : Set Site)) ∧
      Strong C (fun i => borel (p i) (exchange (X i))) (G.terminal (factor J*s) x) := by
  let a (i : ℕ) := ⌊s*n i⌋₊
  let p (i : ℕ) := distance (a i) J
  have hn := h.strict.tendsto_atTop.mono_left hu
  have hr : Tendsto (fun i => (a i:ℝ)/n i) u (𝓝 s) := radius_limit hn hs
  have hp : Tendsto (fun i => (p i:ℝ)/n i) u (𝓝 (factor J*s)) := plate_limit hr J
  have hw := hB.exterior s hs a hr p hp
  have hh := inner_scale hu h hs hA
  have hwide : ∀ᶠ i in u, 2 ≤ a i ∧ 8 * a i < p i := by
    filter_upwards [(Mirror.scaled_support h.small hs).filter_mono hu] with i hi
    have h₂ : 2 ≤ a i := (h.start i).trans hi
    have h₃ := Nat.mul_le_mul_right (2*a i) (Nat.pow_le_pow_right (by decide : 0 < 2) hB.start)
    refine ⟨h₂,?_⟩
    unfold p distance
    omega
  have hm : Mixing.Priced (u : Filter ℕ) a (fun i => exchange (X i)) A := by
    refine hh.mono fun i hi => ⟨hi.1,?_,hi.2.2⟩
    exact hi.2.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (Nat.sub_le _ _)))
  obtain ⟨x,hx,hv⟩ := hw.factor ht (hwide.mono fun _ hi => hi.1)
    (hwide.mono fun _ hi => hi.2) (G.terminal_injective (mul_pos (factor_pos J) hs)) hB.price.le ha hm
  refine ⟨x,p,hx,hp,?_,hv.strong (approximate_signed (hB.pure _ hs a hr) ?_ ha hh)⟩
  · filter_upwards [hm,hwide] with i hi hi'
    exact ⟨hi.1,hi.2.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega)))⟩
  · filter_upwards [hwide] with i hi
    omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample
