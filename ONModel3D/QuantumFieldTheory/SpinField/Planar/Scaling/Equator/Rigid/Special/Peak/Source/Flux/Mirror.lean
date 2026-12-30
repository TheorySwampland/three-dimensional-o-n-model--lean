module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Tested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At any fixed distant plane, the true special flux on a
shrinking shell gives the zero physical vector. Its marked center
may be an arbitrary scalar with bounded cubic price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Entries)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw tensor)
open WallFilter (Polar Scalar Reading)
open scoped Topology

open Primitive (Access Control)
open Thermal.Exclusion.Detection.Mixing (borel borel_norm)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)

structure Stage (g : Control) (F : Frame) (U : Raw) (Z : Observable) (u v P M : ℝ)
    (Y : ℝ → FieldLaw 2) (O : Set (FieldLaw 2)) (T : ℝ) : Prop where
  free : IsFreeBoundaryState betaChi F.ν
  positive : 0 < u
  room : 128 ≤ u * exp F.t
  cubic : CubicTensor U
  scalar : Scalar F.A
  entries : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A)
  mark : Scalar Z
  bounded : IsBoundedObservable Z
  support : DependsOn Z (box (Count.inner (exp F.t) u) : Set Site)
  cost : u^3 * prediction Z (Count.inner (exp F.t) u) ≤ M
  access : Access g F.ν Y O T
  start : T ≤ F.t + log (128*u)
  range : 128*u ≤ v
  visit : ∀ x ∈ Icc (F.t + log (128*u)) (F.t + log v), Y x ∈ O

variable {g : Control} {F : Frame} {U : Raw} {Z : Observable} {u v P M T : ℝ}
    {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}

theorem Stage.read (h : Stage g F U Z u v P M Y O T) (k : Fin 3) :
    Reading F.ν (v * exp F.t) (marked F U u Z k) := by
  have hp := marked_polar h.cubic h.scalar h.entries h.mark
  refine (marked_reading h.free h.positive h.room h.entries h.bounded h.support hp k).mono ?_
  linarith only [mul_le_mul_of_nonneg_right h.range (exp_pos F.t).le, h.room]

theorem mirror_bound (g : Control) : ∃ C > (0:ℝ),
    ∀ {F : Frame} {U : Raw} {Z : Observable} {u v P M T : ℝ}
      {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)} {p : ℕ},
    Stage g F U Z u v P M Y O T → 8 * ⌊v * exp F.t⌋₊ < p → ∀ k : Fin 3,
      ‖borel p (marked F U u Z k)‖ ≤
        C * P * M * u^(4*g.δ) * v^(-(2+4*g.δ)) := by
  obtain ⟨D, hD, hd⟩ := cost_inner Current.bounded_twist
  obtain ⟨C, hC, hc⟩ := transfer g
  refine ⟨D * C, mul_pos hD hC, ?_⟩
  intro F U Z u v P M T Y O p h hp k
  have hr : 2 ≤ ⌊v * exp F.t⌋₊ := by
    apply Nat.le_floor
    push_cast
    linarith only [mul_le_mul_of_nonneg_right h.range (exp_pos F.t).le, h.room]
  have hu := h.read k
  rw [borel_norm hu.bounded hu.support (by omega)]
  have hw := mirror_le_prediction_bounded Threshold.free_at_chi (by omega) hD (hd _ hr)
    hu.bounded hu.support hp
  have hm := hc h.free h.positive h.room h.cubic h.scalar h.entries h.mark h.bounded
    h.support h.cost h.access h.start h.range h.visit
  have hk : prediction (marked F U u Z k) ⌊v * exp F.t⌋₊ ≤
      WallFilter.m (v * exp F.t) (marked F U u Z) :=
    Finset.single_le_sum (f := fun i => prediction (marked F U u Z i) ⌊v * exp F.t⌋₊)
      (fun _ _ => prediction_nonneg ..) (Finset.mem_univ k)
  exact (hw.trans (mul_le_mul_of_nonneg_left (hk.trans hm) hD.le)).trans_eq (by ring)

theorem vanishing {ι : Type*} {l : Filter ι} {F : ι → Frame} {U : ι → Raw}
    {Z : ι → Observable} {u : ι → ℝ} {p : ι → ℕ}
    (hu : Tendsto u l (𝓝 0))
    (h : ∀ᶠ i in l, Stage g (F i) (U i) (Z i) (u i) v P M Y O T)
    (hp : ∀ᶠ i in l, 8 * ⌊v * exp (F i).t⌋₊ < p i) (k : Fin 3) :
    Tendsto (fun i => borel (p i) (marked (F i) (U i) (u i) (Z i) k)) l (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := mirror_bound g
  have hd : 0 < 4*g.δ := by linarith only [g.gap.1]
  have hh := ((hu.rpow_const (Or.inr hd.le)).const_mul (C*P*M)).mul_const (v^(-(2+4*g.δ)))
  rw [Real.zero_rpow hd.ne', mul_zero, zero_mul] at hh
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) (h.and hp |>.mono fun _ hi => hc hi.1 hi.2 k) hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end
