module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Containment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin

/-! A selected center has a uniform margin from its parent wall.
Previously retained answers inherit that margin at the current child
level and at the later of the stopping levels of a pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window Equator.Window.Ramp Equator.Window.Ramp.Budget
open Equator.Window.Ramp.Budget.Geometry
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {U : Finset Site} {i u v : ℕ} (ω : t.Ω U) {a b : ↥(t.B U)}

theorem outside_parent_distance (hi : i < t.f) (hb : b ∈ t.selected ω)
    {y : Site} (hy : y ∉ t.parent (location t.r ω b) i) :
    2 * ((t.r:ℝ) * N^(t.height (i+1)-t.σ)) < dist y (location t.r ω b) :=
  lt_of_not_ge fun hd => hy (t.parent_of_dist hi ω hb hd)

theorem outside_child_distance (hi : i < t.f) (hpos : 0 < i) (hb : b ∈ t.selected ω)
    {o y : Site} (hout : location t.r ω b ∉ t.child o i) (hy : y ∈ t.child o i) :
    2 * ((t.r:ℝ) * N^(t.height i-t.σ)) < dist y (location t.r ω b) := by
  cases i with
  | zero => omega
  | succ i =>
    refine t.outside_parent_distance ω (Nat.lt_of_succ_lt hi) hb fun he => ?_
    have hEq := (t.parent_eq i he).symm.trans (t.parent_eq i hy)
    apply hout
    change location t.r ω b ∈ t.parent o i
    rw [← hEq]
    exact t.center_mem _ _

theorem exterior_distance (hi : i < t.f) (hb : b ∈ t.selected ω)
    (hinside : location t.r ω b ∈ t.parent (location t.r ω a) i)
    {y : Site} (hy : y ∉ t.parent (location t.r ω a) i) :
    2 * ((t.r:ℝ) * N^(t.height (i+1)-t.σ)) < dist y (location t.r ω b) :=
  t.outside_parent_distance ω hi hb (fun he => hy ((t.parent_eq i hinside) ▸ he))

theorem old_pair_distance (hu : u < t.f) (hv : v < t.f)
    (ha : a ∈ t.selected ω) (hb : b ∈ t.selected ω)
    (h : Disjoint (t.parent (location t.r ω a) u) (t.parent (location t.r ω b) v)) :
    2 * ((t.r:ℝ) * N^(t.height (max u v + 1)-t.σ)) <
      dist (location t.r ω a) (location t.r ω b) := by
  rcases le_total u v with huv | hvu
  · rw [max_eq_right huv]
    exact t.outside_parent_distance ω hv hb (disjoint_left.mp h (t.center_mem _ u))
  · rw [max_eq_left hvu, dist_comm]
    exact t.outside_parent_distance ω hu ha (disjoint_left.mp h.symm (t.center_mem _ v))

theorem parent_disjoint_of_not_mem {o p : Site} (hui : u ≤ i) (hout : o ∉ t.parent p i) :
    Disjoint (t.parent o u) (t.parent p i) := by
  rcases t.parent_nested o p hui with h | h
  · exact (hout (h (t.center_mem _ u))).elim
  · exact h

theorem old_trial_disjoint_child (hu : u < t.f) (hui : u < i) (hb : b ∈ t.selected ω)
    {o : Site} (hout : location t.r ω b ∉ t.child o i) :
    Disjoint (neighborhood (move (location t.r ω b) (box (2*t.length u)))) (t.child o i) := by
  cases i with
  | zero => omega
  | succ i =>
    exact (t.parent_disjoint_of_not_mem (show u ≤ i by omega) hout).mono_left
      (t.trial_neighborhood hu ω hb)

theorem old_trials_disjoint (hu : u < t.f) (hv : v < t.f)
    (ha : a ∈ t.selected ω) (hb : b ∈ t.selected ω)
    (h : Disjoint (t.parent (location t.r ω a) u) (t.parent (location t.r ω b) v)) :
    Disjoint (neighborhood (move (location t.r ω a) (box (2*t.length u))))
      (neighborhood (move (location t.r ω b) (box (2*t.length v)))) :=
  h.mono (t.trial_neighborhood hu ω ha) (t.trial_neighborhood hv ω hb)

/-- The distance criterion used to choose a fresh box for each old answer. -/
theorem disjoint_neighborhood_of_distance {o p : Site} {s r : ℕ}
    (h : (s:ℝ) + 1 + r < dist o p) :
    Disjoint (neighborhood (move o (box s))) (move p (box r)) := by
  refine disjoint_left.mpr fun y hy hz => not_lt_of_ge ?_ h
  have h₁ := Bridge.in_cube.mp (Prediction.surround _ _ hy)
  have h₂ := Bridge.in_cube.mp hz
  rw [Nat.cast_succ] at h₁
  exact (dist_triangle o y p).trans (add_le_add ((dist_comm _ _).trans_le h₁) h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
