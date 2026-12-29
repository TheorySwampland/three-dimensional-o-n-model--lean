module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Local
import UniqueCFT.Geometry.Sector.Prior
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Spacetime test windows in the null coordinates of the physical axis network. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter Set
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_time)
open UniqueCFT.Geometry.Wedge (Point ofSpaceTime)
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Geometry.RayCut (depth)
open UniqueCFT.Geometry.Sector (cone price cone_of_prior)
open UniqueCFT.Geometry.Cone (vertical)

def location (a : ℝ) (p : ℝ × Plane) : Point := ofSpaceTime (a + p.1) (p.2 0) (p.2 1)

theorem location_place (a s : ℝ) (y : Plane) :
    location a (s, y) = ofSpaceTime (place (a + s) y 0) (place (a + s) y 1) (place (a + s) y 2) := by
  have h (i : Fin 2) : place (a + s) y ((0 : Fin 3).succAbove i) = y i := by
    rw [place, Pi.add_apply, Pi.smul_apply,
      ConstructiveQFT.Model.Ising3D.ScalingLimit.coordinatePacketTransverse_at_axis]
    simp [Critical.Rotation.axis]
  have h₁ : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := by decide
  have h₂ : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := by decide
  rw [place_time, ← h₁, ← h₂, h, h]
  rfl

private theorem time_chart (t z x : ℝ) : time (ofSpaceTime t z x) = t := by
  unfold time ofSpaceTime
  dsimp only
  ring

private theorem position_chart (t z x : ℝ) : position (ofSpaceTime t z x) = ⟨x, z⟩ := by
  apply Complex.ext <;> simp [position, ofSpaceTime]

private theorem position_norm (t : ℝ) (y : Plane) : ‖position (ofSpaceTime t (y 0) (y 1))‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [position_chart, Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, add_comm]
  simp only [pow_two]

theorem location_mem {a d : ℝ} {p : ℝ × Plane}
    (h : ‖p.2‖ < min (a + p.1) (d - p.1)) : location a p ∈ cone (vertical (a + d)) := by
  let T := a + d
  let tip := ofSpaceTime T 0 0
  have h₁ := (lt_min_iff.mp h).1
  have h₂ := (lt_min_iff.mp h).2
  have hT : 0 < T := by dsimp [T]; linarith only [h₁, h₂, norm_nonneg p.2]
  have htime : time tip = T := time_chart ..
  have hpos : position tip = 0 := position_chart ..
  refine cone_of_prior (p := tip) ?_ ?_ ?_ ?_
  · rw [hpos, norm_zero, htime]
    exact hT
  · rw [location, position_norm, time_chart]
    exact h₁
  · rw [hpos, dist_zero_left, htime, location, position_norm, time_chart]
    dsimp only [T]
    linarith only [h₂]
  · intro y
    have hd : depth 0 tip = T := by simp [tip, depth, ofSpaceTime]
    have hh : UniqueCFT.Geometry.RayCut.height 0 tip = T := by
      simp [tip, UniqueCFT.Geometry.RayCut.height, ofSpaceTime]
    have hx : tip.2.1 = 0 := rfl
    change vertical T y ≤ price tip y
    apply le_of_eq
    rw [vertical, price, hd, hh, hx]
    simp [add_div, one_div]

theorem spacetimeWindow_in_cone {f : ℝ → ℝ} {a d : ℝ} (hf : HasCompactSupport f)
    (ht : tsupport f ⊆ Ioo (-a) d) :
    ∀ᶠ n in atTop, location a '' tsupport (spacetimeWindow f n) ⊆ cone (vertical (a + d)) := by
  obtain ⟨ε, hε, he⟩ := spacetimeWindow_clearance hf ht
  filter_upwards [he] with n hn
  rintro _ ⟨p, hp, rfl⟩
  exact location_mem ((lt_add_of_pos_right _ hε).trans (hn hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
