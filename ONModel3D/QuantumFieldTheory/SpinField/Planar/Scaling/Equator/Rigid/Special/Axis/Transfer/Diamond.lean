module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Coordinates
import UniqueCFT.Geometry.Sector.Prior
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Vertical diamonds in the test coordinates and in the vacuum net coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Filter Set QFTInfra.Foundation
open Projection.Inversion (plane)
open UniqueCFT.Geometry.Wedge (ofSpaceTime shifted)
open UniqueCFT.Geometry.Cone (vertical)
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Geometry.Sector (cone cone_anti cone_future tilted_le_vertical tilted_zero
  projection projection_ofSpaceTime)
open scoped Topology

def diamond (a b : ℝ) : Set (Point 2) := {x | ‖plane x‖ < a + x 0 ∧ ‖plane x‖ < b - x 0}

def past (b : ℝ) : Set (Point 2) := {x | ‖plane x‖ < b - x 0}

private theorem continuous_plane : Continuous (plane : Point 2 → _) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_apply i.succ)

theorem past_open (b : ℝ) : IsOpen (past b) :=
  isOpen_lt continuous_plane.norm (continuous_const.sub (continuous_apply 0))

theorem diamond_open (a b : ℝ) : IsOpen (diamond a b) :=
  (isOpen_lt continuous_plane.norm (continuous_const.add (continuous_apply 0))).inter (past_open b)

theorem diamond_subset_past (a b : ℝ) : diamond a b ⊆ past b := fun _ hx => hx.2

theorem diamond_nonempty {a b : ℝ} (h : 0 < a + b) : (diamond a b).Nonempty := by
  let x : Point 2 := ![(b - a) / 2, 0, 0]
  have hz : plane x = 0 := by
    ext i
    fin_cases i <;> rfl
  refine ⟨x, ?_⟩
  change ‖plane x‖ < a + (b-a)/2 ∧ ‖plane x‖ < b - (b-a)/2
  rw [hz, norm_zero]
  constructor <;> linarith

theorem past_nonempty (b : ℝ) : (past b).Nonempty :=
  (diamond_nonempty (a := 1-b) (b := b) (by linarith)).mono (diamond_subset_past _ _)

theorem diamond_mono (b : ℝ) : Monotone (fun a => diamond a b) := by
  intro a a' h x hx
  exact ⟨hx.1.trans_le (add_le_add_left h _), hx.2⟩

theorem diamond_iUnion {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (b : ℝ) :
    (⋃ n, diamond (a n) b) = past b := by
  refine (iUnion_subset fun n => diamond_subset_past (a n) b).antisymm ?_
  intro x hx
  obtain ⟨n,hn⟩ := ((tendsto_atTop.1 ha) (‖plane x‖ - x 0 + 1)).exists
  exact mem_iUnion.mpr ⟨n, ⟨by linarith, hx⟩⟩

private theorem plane_norm_sq (x : Point 2) : ‖plane x‖ ^ 2 = (x 1)^2 + (x 2)^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  change ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2 = _
  simp [Real.norm_eq_abs, sq_abs]

private theorem past_tip {t u : ℝ} {x : Point 2} (ht : 0 < t)
    (hp : ofSpaceTime u (x 1) (x 2) ∈ cone (vertical t)) : ‖plane x‖ < t - u := by
  let w : ℂ := ⟨-x 1,-x 2⟩
  have hn : ‖w‖ = ‖plane x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.normSq_apply, plane_norm_sq]
    change -x 1 * -x 1 + -x 2 * -x 2 = _
    ring
  have hc := cone_anti (tilted_le_vertical ht (zero_le_one : (0 : ℝ) ≤ 1) w.arg) hp
  rw [tilted_zero ht] at hc
  have he : projection w.arg (ofSpaceTime u (x 1) (x 2)) = u + ‖w‖ := by
    rw [projection_ofSpaceTime]
    have hcos : ‖w‖ * Real.cos w.arg = -x 1 := Complex.norm_mul_cos_arg w
    have hsin : ‖w‖ * Real.sin w.arg = -x 2 := Complex.norm_mul_sin_arg w
    linear_combination -Real.cos w.arg * hcos - Real.sin w.arg * hsin +
      ‖w‖ * Real.sin_sq_add_cos_sq w.arg
  have hl : projection w.arg (ofSpaceTime u (x 1) (x 2)) < t := hc.2.2
  rwa [he, hn, add_comm, ← lt_sub_iff_add_lt] at hl

private theorem future_tip {t u : ℝ} {x : Point 2}
    (hp : ofSpaceTime u (x 1) (x 2) ∈ cone (vertical t)) : ‖plane x‖ < u := by
  have hpos : position (ofSpaceTime u (x 1) (x 2)) = ⟨x 2, x 1⟩ := by
    apply Complex.ext <;> simp [position, ofSpaceTime]
  have htime : time (ofSpaceTime u (x 1) (x 2)) = u := by
    unfold time ofSpaceTime
    dsimp only
    ring
  have hn : ‖position (ofSpaceTime u (x 1) (x 2))‖ = ‖plane x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hpos, Complex.sq_norm, Complex.normSq_apply, plane_norm_sq]
    change x 2 * x 2 + x 1 * x 1 = _
    ring
  simpa only [hn, htime] using cone_future hp

theorem diamond_image {a b : ℝ} (h : 0 < a+b) :
    Margin.wedgeCoordinates '' diamond a b = shifted (ofSpaceTime a 0 0) (cone (vertical (a+b))) := by
  have htranslate (x : Point 2) : Margin.wedgeCoordinates x + ofSpaceTime a 0 0 =
      ofSpaceTime (a + x 0) (x 1) (x 2) := by
    rw [Margin.wedgeCoordinates_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [ofSpaceTime] <;> ring
  ext q
  obtain ⟨x, rfl⟩ := Margin.wedgeCoordinates.surjective q
  have himage : Margin.wedgeCoordinates x ∈ Margin.wedgeCoordinates '' diamond a b ↔
      x ∈ diamond a b := by
    constructor
    · rintro ⟨z, hz, he⟩
      exact Margin.wedgeCoordinates.injective he ▸ hz
    · intro hx
      exact ⟨x,hx,rfl⟩
  rw [himage]
  change x ∈ diamond a b ↔ Margin.wedgeCoordinates x + ofSpaceTime a 0 0 ∈ cone (vertical (a+b))
  rw [htranslate]
  constructor
  · intro hx
    change Margin.location a (x 0, plane x) ∈ cone (vertical (a+b))
    exact Margin.location_mem (lt_min_iff.mpr hx)
  · intro hx
    refine ⟨future_tip hx, ?_⟩
    have hp := past_tip h hx
    change ‖plane x‖ < b - x 0
    linarith only [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
