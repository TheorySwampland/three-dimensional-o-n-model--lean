module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Orbit.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Scale
import Mathlib.Tactic.Linarith

/-! Normalizing the two point sources by reciprocal factors does
not change their product. Under this normalization, the two common
plane frames see identical endpoint vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum predict)
open Cross.Plane (State)
open Transfer (plane)
open Positive.Opposite (reverse)
open Stiffness.Markov (upper lower reindex mirror)
open Mixing (average averaged wave_average wave_smul)
open Positive.Cross (wave Space Frame)
open Selection.Threshold (Fiber)
open Cone (Realizes)

variable {h p q : ℕ} {X Y : Observable} {c : ℝ}

open Mixing (pull)

variable {ι : Type} {l : Filter ι} {P : Fiber}
    {A : Frame P l} {v : P.E} {t d y : ℝ}

open Cross.Ratio (frame)
open Delete.Exterior (Motion)

variable {w : ι → Observable} {z : ι → ℤ} {r : ℝ}

theorem Left.scale (h : Left A z w v) (hc : 0 < c) :
    Left A z (fun i => c • w i) (c • v) := by
  refine ⟨h.positive.mono fun i hi σ => mul_nonneg hc.le (hi σ),
    h.early.mono fun i hi _ _ he => congrArg (c * ·) (hi he),?_⟩
  simpa only [forecast_smul] using h.limit.scale c

theorem Right.scale (h : Right A z w v) (hc : 0 < c) :
    Right A z (fun i => c • w i) (c • v) := by
  refine ⟨h.positive.mono fun i hi σ => mul_nonneg hc.le (hi σ),
    h.late.mono fun i hi _ _ he => congrArg (c * ·) (hi he),?_⟩
  simpa only [forecast_smul] using h.limit.scale c

theorem cancel_weight (hr : 0 < r) (d : ℝ) (X Y : Observable) (σ : SpinConfiguration 2) :
    (r^d • X) σ * (r^(-d) • Y) σ = X σ * Y σ := by
  simp only [ContinuousMap.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,one_mul]

variable [CompleteSpace P.E] {G : Motion P} {N' : ι → ℕ}

theorem Left.dilated (hr : 0 < r) (ht : 0 < t)
    (h : Left A z w (G.orbit d v (r*t))) :
    Left (frame A G r) z (fun i => r^d • w i) (G.orbit d v t) := by
  have hv := h.scale (Real.rpow_pos_of_pos hr d)
  rw [← G.act d v hr ht] at hv
  exact ⟨hv.positive,hv.early,reframe hr hv.limit⟩

theorem Right.dilated (hr : 0 < r) (ht : 0 < t) (hy : 0 < y)
    (h : Right A z w ((r*y)^(2*d) • G.orbit d v (r*t))) :
    Right (frame A G r) z (fun i => r^(-d) • w i) (y^(2*d) • G.orbit d v t) := by
  have hv := h.scale (Real.rpow_pos_of_pos hr (-d))
  have he : r^(-d) • ((r*y)^(2*d) • G.orbit d v (r*t)) =
      G.L r (y^(2*d) • G.orbit d v t) := by
    rw [map_smul,G.act d v hr ht,smul_smul,smul_smul,Real.mul_rpow hr.le hy.le,← mul_assoc,
      ← Real.rpow_add hr,show -d+2*d = d by ring,mul_comm]
  rw [he] at hv
  exact ⟨hv.positive,hv.late,reframe hr hv.limit⟩

theorem frame_pull {κ : Type} {l' : Filter κ} {j : κ → ι} (A : Frame P l) (G : Motion P)
    (hj : Tendsto j l' l) (hr : 0 < r) :
    pull (frame A G r) hj = frame (pull A hj) G r := by
  simp only [frame,dite_eq_left hr,pull]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end
