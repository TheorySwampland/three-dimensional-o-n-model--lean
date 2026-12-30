module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Marked.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Rotation.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Probe.Signal

/-! The local and radial channels of one thermal observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain
open QFTInfra.Foundation Matrix MeasureTheory
open Critical NonGaussian Scaling Filter
open Response (mesh mesh_val)
open scoped ContDiff Topology
open Stress.Fixed.Construction.Mesh.Chain.Variation
open Stress.Fixed.Construction.Mesh.Chain.Marked (height radial ordinaryPlan cutoff localChannel span external
  probePlan Fits included axis first_expansion)
open Root (Nets)
open Critical.Interaction hiding radius

variable {β : ℝ}
structure Setting (β : ℝ) (ν : Grid.Law) (W : Grid.Window) (z : Spacing → Spacing)
    (k n : ℕ) (h D : ℝ) (L : ℕ) : Prop where
  lattice : 0 < n
  fraction : 0 < h
  small : h ≤ 1
  large : 1 ≤ h * Real.exp L
  schedule : Report.Schedule β ν W k (n * h) D L
  regular : ModestAt W k L
  radialCost : Report.floorCost radial 4 ≤ L
  radialRegular : ModestAt radial 4 L
  bounded : height ν z n h ≤ 2

variable {ν : Grid.Law} {W : Grid.Window} {z : Spacing → Spacing} {n L : ℕ}
    {h D : ℝ} {N : Nets} {b : Bool} {w : Nets.Sample}

namespace Setting

variable (s : Setting β ν W z N.k n h D L)

include s

theorem ordinary_room : Room β (ordinaryPlan ν W N.k n L) (n*h) D L := by
  refine ⟨s.schedule, s.regular, rfl, ?_, ?_, Nat.le_ceil _⟩
  · exact mul_le_of_le_one_right (Nat.cast_nonneg _) s.small
  change (n : ℝ) ≤ (n : ℝ) * h * Real.exp L
  rw [mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) s.large

theorem radial_schedule : Report.Schedule β ν radial 4 (n*h) D L :=
  ⟨s.schedule.control, s.schedule.radius, le_rfl, s.radialCost,
    s.schedule.degree, s.schedule.rotation⟩

theorem probe_room : Room β (probePlan ν n (cutoff n L)) (n*h) D L :=
  ⟨s.radial_schedule, s.radialRegular, rfl, s.ordinary_room.lower,
    s.ordinary_room.upper, Nat.le_ceil _⟩

theorem span_large : 4 ≤ span n h := by
  have he := s.schedule.control.length_ge s.schedule.radius
  unfold span
  linarith only [he]

theorem external_fits {x : Point 2} (hx : radius x ≤ Real.exp L / 32) (c : Fin 2) :
    Fits (external ν z n h x c) (n*h) L 0 := by
  have he := s.schedule.control.pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (n : ℝ) * h ≤ 64 * n * h
    linarith only [he]
  · change 64 * (n : ℝ) * h ≤ 64 * (n * h)
    exact le_of_eq (mul_assoc _ _ _)
  · simp only [external]
    split
    · exact s.bounded
    norm_num
  simpa only [external, Nat.cast_zero, mul_zero, add_zero] using hx

theorem local_fits {i : Site} (hℓ : N.length b = n*h)
    (hi : radius ((mesh n).val • N.point w (b,i)) ≤ Real.exp L / 32) (c : Fin 2) :
    Fits (localChannel N b w n i c) (n*h) L 0 := by
  refine ⟨hℓ.ge, ?_, N.height_le _ _, ?_⟩
  · change N.length b ≤ 64 * (n * h)
    linarith only [hℓ, s.schedule.control.pos]
  simpa only [localChannel, Nat.cast_zero, mul_zero, add_zero] using hi

theorem center (i : Site) (c : Fin 2) :
    (ordinaryPlan ν W N.k n L).center (localChannel N b w n i c) =
      N.point w (b,i) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr s.lattice
  simp only [Plan.center, ordinaryPlan, localChannel, mesh_val s.lattice, zero_add,
    smul_inv_smul₀ hp.ne']

theorem ratio (hℓ : N.length b = n*h) (i : Site) (c : Fin 2) :
    (ordinaryPlan ν W N.k n L).ratio (localChannel N b w n i c) = h⁻¹ := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr s.lattice
  change (n : ℝ) / N.length b = h⁻¹
  rw [hℓ, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

theorem channel (hℓ : N.length b = n*h) {i : Site}
    (hi : radius ((mesh n).val • N.point w (b,i)) ≤ Real.exp L / 32)
    (a : Option Chain.Label) (c : Fin 2) :
    W.channel ν (cutoff n L) N.k (N.length b) w.1 (N.height w (b,i)) (N.point w (b,i)) a c =
      Response.Root.channel N b w W ν i a c := by

  have hr : ‖N.point w (b,i)‖ + N.length b / 2 ≤ cutoff n L := by
    have he := s.ordinary_room.fits_box (s.local_fits hℓ hi c) (by decide)
    rw [s.center] at he
    exact he.le
  funext σ
  rw [W.channel_eq_tsum (included N.hk (N.length_four _) hr)]
  unfold Response.Root.channel
  exact (W.channel_eq_tsum (fun v hv =>
    Response.Root.extent_covers W ν N.hk (N.length_four _) _ _ _ _ v hv) c σ).symm

theorem ordinary_signal (hℓ : N.length b = n*h) {i : Site}
    (hi : radius ((mesh n).val • N.point w (b,i)) ≤ Real.exp L / 32) (c : Fin 2) :
    (ordinaryPlan ν W N.k n L).signal (localChannel N b w n i c) =
      Response.Root.channel N b w W ν i none c := by
  rw [Plan.signal, s.center]
  exact s.channel hℓ hi none c

theorem ordinary_first (hℓ : N.length b = n*h) {i : Site}
    (hi : radius ((mesh n).val • N.point w (b,i)) ≤ Real.exp L / 32)
    (c : Fin 2) (a : Chain.Label) (σ : SpinConfiguration 2) :
    (ordinaryPlan ν W N.k n L).first (localChannel N b w n i c) a σ =
      ∑ d, value (globalProbe ((mesh n).val • N.point w (b,i)) d) (Chain.probe a) *
        (cost h⁻¹ d • Response.Root.channel N b w W ν i (some d) c) σ := by

  rw [first_expansion]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [axis, s.center, s.ratio hℓ, ← s.channel hℓ hi]
  rfl

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain.Marked
end
