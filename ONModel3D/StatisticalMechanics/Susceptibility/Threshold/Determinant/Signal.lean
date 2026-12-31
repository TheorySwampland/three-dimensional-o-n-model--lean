module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Peak
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Normalize
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Forward

/-! Translate the normalized peak by a bounded physical displacement.
One dyadic step of clearance preserves disjointness from the detector.
The same far-support condition works for all fixed local boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant

open Filter PhaseDiagram Synchronous Direction Projection QuantumFieldTheory.SpinField
open Decay.Tensor (corner norm_corner_le)
open NonGaussian.Bridge.Arm (relabel)
open NonGaussian.Height (point)
open Planar.Scaling.Thermal.Bond (width ball mem_ball box_subset_ball)
open Line (moveBy)
open scoped Topology

theorem isTest_move {X : Reading} (a : Site) (h : IsTest X) : IsTest (moveBy a X) := by
  induction h with
  | zero => rw [map_zero]; exact .zero
  | add _ _ hx hy => rw [map_add]; exact .add hx hy
  | smul hc _ hx => rw [map_smul]; exact .smul hc hx
  | cosine p => exact .cosine (relabel (a + ·) p)

theorem positive_move {X : Reading} (a : Site) (h : Positive X) : Positive (moveBy a X) := by
  obtain ⟨U,hU,c,rfl⟩ := h
  refine ⟨_,isTest_move a hU,c,?_⟩
  rw [map_add,map_smul]
  rfl

private theorem corner_bound {R : ℕ} (hR : 1 ≤ R) (y : Point) :
    ‖point (corner R y)‖ ≤ (R:ℝ) * (‖y‖ + 2) := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hn : (R:ℝ) ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have he : point (corner R y) = (R:ℝ) • Decay.Tensor.point R (corner R y) := by
    ext i
    exact (mul_div_cancel₀ _ hn).symm
  rw [he, norm_smul, Real.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ y).trans ?_) (Nat.cast_nonneg _)
  linarith only [norm_corner_le hR y, div_le_self (by norm_num : (0:ℝ) ≤ 2) hr]

private theorem move_outside {Y : Reading} {r : ℝ} {v : Site}
    (h : DependsOn Y (ball (2*r) : Set Site)ᶜ) (hv : ‖point v‖ ≤ r) :
    DependsOn (moveBy (-v) Y) (ball r : Set Site)ᶜ := by
  intro σ τ he
  apply h
  intro u hu
  refine he (-v+u) (fun hf => hu (mem_ball.mpr ?_))
  have ht := (norm_add_le (point v) (point (-v+u))).trans_lt
    (add_lt_add_of_le_of_lt hv (mem_ball.mp hf))
  rwa [← NonGaussian.Height.Short.point_add, add_neg_cancel_left, ← two_mul] at ht

variable {F : ℕ → Frame} {s n J : ℕ → ℕ} {β B : ℝ}

/-- The denominator and second moment are measured at the same detector.
At mesh R, the retained exterior ball has radius 2^J R / 4. -/
structure Signal (β : ℝ) (F : ℕ → Frame) (R J : ℕ → ℕ) (B : ℝ) : Prop where
  base : 0 < B
  far : Tendsto J atTop atTop
  amplitude : ∃ c > (0:ℝ), ∀ᶠ i in atTop, c ≤ B^(J i) * (F i).H
  norm : ∃ C > (0:ℝ), ∀ᶠ i in atTop, ‖Line.read (XY.freeState β) (F i).Y‖ ≤ C
  positive : ∀ᶠ i in atTop, Positive (F i).Y
  exterior : ∀ᶠ i in atTop, DependsOn (F i).Y (ball (width (2^(J i)) (R i)) : Set Site)ᶜ

theorem Signal.outside {R : ℕ → ℕ} (h : Signal β F R J B) (hr : Tendsto R atTop atTop)
    (A : ℕ) : ∀ᶠ i in atTop, DependsOn (F i).Y (box (A*R i) : Set Site)ᶜ := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).comp h.far
  filter_upwards [ht.eventually_gt_atTop (8*A),hr.eventually_ge_atTop 1,h.exterior]
    with i hi hp hy
  apply hy.mono
  refine Set.compl_subset_compl.mpr (Finset.coe_subset.mpr (box_subset_ball ?_))
  rw [width, Nat.cast_mul]
  change 8 * (A:ℝ) < (2:ℝ)^(J i) at hi
  linarith only [mul_lt_mul_of_pos_right hi (Nat.cast_pos.mpr hp : 0 < (R i:ℝ))]

private theorem Signal.translated (h : Signal β F (mesh s n) J B)
    (hs : Tendsto s atTop atTop) (y : Point) :
    ∀ᶠ i in atTop, DependsOn (moveBy (-(corner (mesh s n i) y)) (F i).Y)
      (ball ((2:ℝ)^(n i + (J i-1))*s i) : Set Site)ᶜ := by
  have ht := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)).comp h.far
  filter_upwards [ht.eventually_ge_atTop (8*(‖y‖+2)),h.far.eventually_ge_atTop 1,
    (mesh_late hs n).eventually_ge_atTop 1,h.exterior] with i hi hj hr he
  have hw : width (2^(J i)) (mesh s n i) = 2 * ((2:ℝ)^(n i + (J i-1))*s i) := by
    rw [width_scaled,width_mesh, pow_add, ← mul_assoc 2, mul_left_comm 2, ← pow_succ',
      Nat.sub_add_cancel hj]
    ring
  rw [hw] at he
  apply move_outside he
  refine (corner_bound hr y).trans ?_
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num), ← hw, width]
  change 8 * (‖y‖ + 2) ≤ (2:ℝ)^(J i) at hi
  linarith only [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (mesh s n i) :
    0 ≤ (mesh s n i:ℝ))]

theorem Signal.vanishing {X : ℕ → Reading} {U : ℝ} (h : Signal β F (mesh s n) J B)
    (hβ : 0 ≤ β) (hB : B < U) (hs : Tendsto s atTop atTop)
    (hp : Orbit.Peak (dyadic (XY.freeState β) s X) U n)
    (hx : ∀ᶠ i in atTop, E (XY.freeState β) (X i) = 0 ∧ Positive (X i))
    (hm : ∀ᶠ i in atTop, ∀ y, (F i).X y =
      moveBy (corner (mesh s n i) y) (normalized (XY.freeState β) (X i) (width 1 (mesh s n i))))
    (y : Point) : Vanishing β F y := by
  obtain ⟨c,hc,hh⟩ := h.amplitude
  obtain ⟨C,hC,hY⟩ := h.norm
  constructor
  · filter_upwards [hh,h.positive,hx,hm] with i hi hy hx' he
    rw [he]
    exact ⟨pos_of_mul_pos_right (hc.trans_le hi) (pow_pos h.base _).le,
      positive_move _ (normalized_positive hx'.2),hy⟩
  refine Line.peak_zero hβ h.base hB hc hC h.far hh hp
    (X := X) (z := fun i => corner (mesh s n i) y) (r := fun i k => (2:ℝ)^k*s i)
    ?_ (hY.and (h.translated hs y))
  filter_upwards [hx,hm] with i hi he
  refine ⟨hi.1,?_,fun _ => rfl⟩
  rw [he,normalized,mesh_D _ _ _ X]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant
end
