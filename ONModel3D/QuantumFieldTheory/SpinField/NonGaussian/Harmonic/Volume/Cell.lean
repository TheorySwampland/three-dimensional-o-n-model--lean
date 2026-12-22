module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Cell

/-! Integrate the magnetic response on the union of the lattice cells. Boxes are closed on the lattice and their scaled boundaries have zero limiting volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume

open Filter MeasureTheory QFTInfra.Foundation Threshold Spatial
open Long.Profile (Selected)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Charge.Tail (radius)
open NearLeg (cast_radius)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Point 2}
    {i m r R : ℕ} {x : Site} {a C t η : ℝ}

def scale (i : ℕ) : OrderedPhase.Scale := ⟨(2:ℝ)^i, pow_pos (by norm_num) _⟩

def cut (ν : ProbabilityMeasure (SpinConfiguration 2)) (i m : ℕ) (x : Site) :=
  if x ∈ box m then twoPoint ν x / axial ν (2^i) else 0

def window (ν : ProbabilityMeasure (SpinConfiguration 2)) (i m : ℕ) (X : Point 2) :=
  cut ν i m (index i X)

theorem outside (ν : ProbabilityMeasure (SpinConfiguration 2)) (i m : ℕ) :
    ∀ x ∉ box m, cut ν i m x = 0 := fun _ hx => ite_eq_right hx

theorem integrable (ν : ProbabilityMeasure (SpinConfiguration 2)) (i m : ℕ) :
    Integrable (window ν i m) :=
  OrderedPhase.Rotation.integrable_index (scale i) (cut ν i m) (box m) (outside ν i m)

theorem integral_window (ν : ProbabilityMeasure (SpinConfiguration 2)) (i m : ℕ) :
    (∫ X, window ν i m X) = boxSum ν m / (((2:ℝ)^i)^3 * axial ν (2^i)) := by
  have hu := OrderedPhase.Rotation.integral_index (scale i) (cut ν i m) (box m) (outside ν i m)
  refine hu.trans ?_
  rw [tsum_eq_sum (outside ν i m),Finset.sum_congr rfl
    (show ∀ x ∈ box m, cut ν i m x = twoPoint ν x / axial ν (2^i)
      from fun _ hx => ite_eq_left hx),← Finset.sum_div,scale,boxSum,inv_pow]
  ring

theorem mem_iff (i m : ℕ) (X : Point 2) :
    index i X ∈ box m ↔ ‖point i (index i X)‖ ≤ (m:ℝ)/2^i := by
  rw [Critical.mem_box_norm,snap_norm,div_le_div_iff_of_pos_right (by positivity)]

theorem approx (h : Limit.Joint ν η f v) (hx : X ≠ 0) :
    Tendsto (fun a => density ν (v a) X) f (𝓝 (Pair.profile ν f v .magnetic X)) :=
  Pair.moving h .magnetic hx (x := fun a => index (v a) X)
    (grid_limit h.grows tendsto_const_nhds)

theorem window_limit (h : Limit.Joint ν η f v) {r : α → ℕ}
    (hr : Tendsto (fun a => (r a:ℝ)/2^(v a)) f (𝓝 t)) (hx : X ≠ 0) (hs : ‖X‖ ≠ t) :
    Tendsto (fun a => window ν (v a) (r a) X) f
      (𝓝 ((Metric.ball 0 t).indicator (Pair.profile ν f v .magnetic) X)) := by
  have hg := (grid_limit h.grows (tendsto_const_nhds (x := X))).norm
  rcases hs.lt_or_gt with hs|hs
  · rw [Set.indicator_of_mem (by rwa [Metric.mem_ball,dist_zero_right])]
    refine (approx h hx).congr' ?_
    filter_upwards [hg.eventually_lt hr hs] with a ha
    exact (ite_eq_left ((mem_iff ..).mpr ha.le)).symm
  rw [Set.indicator_of_notMem (by rw [Metric.mem_ball,dist_zero_right]; exact hs.not_gt)]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr.eventually_lt hg hs] with a ha
  exact (ite_eq_right (mt (mem_iff ..).mp ha.not_ge)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume
end
