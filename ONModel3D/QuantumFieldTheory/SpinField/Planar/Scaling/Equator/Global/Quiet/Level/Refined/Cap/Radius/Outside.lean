module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Scale
import Mathlib.Tactic.Linarith

/-! Exterior duality for a disk and for an annulus with a moving
outer circle. Both tests use the original chart exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius

open Set Metric Filter
open Loop.Time
open Cell (Dilates ExteriorExact)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {p c : ℂ} {R t r : ℝ}

local notation "M" => planeNet G.net

theorem outside_disk (q : Lower.Source G τ V) (p c : ℂ) (R : ℝ) :
    {t ∈ Ioo 0 (R-dist c p) | ¬ ExteriorExact M (ball p R) (ball c t)}.Countable := by
  have he := Dual.countable_exception q (D := fun t => ball c t) (I := Ioi (0:ℝ))
    (fun _ _ => isBounded_ball) (fun _ _ => isOpen_ball)
    (fun _ ht => ⟨c,mem_ball_self ht⟩)
    (fun _ _ _ _ h => closure_ball_subset_closedBall.trans (closedBall_subset_ball h))
  refine he.mono ?_
  rintro t ⟨ht,h⟩
  have hw : Seamless M := ⟨q.planar,q.circles⟩
  have hR : 0 < R := by linarith only [ht.1,ht.2,(dist_nonneg : 0 ≤ dist c p)]
  refine ⟨ht.1,fun hu => h (Cell.exterior_exact hw isOpen_ball (Cell.disk hw p hR) ?_ hu)⟩
  intro z hz
  exact mem_ball.mpr (by linarith only [dist_triangle z c p,ht.2,mem_ball.mp hz])

theorem outside_ring (q : Lower.Source G τ V) (hd : Dilates G) (p c : ℂ) (R : ℝ) (hr : 0 < r) :
    {t ∈ Ioo r (R-dist c p) |
      ¬ ExteriorExact M (ball p R) (ball c t \ closure (ball c r))}.Countable := by
  let D t := move c t ⁻¹' (ball c t \ closure (ball c r))
  have hh : {t ∈ Ioi r | (M (closure (D t))ᶜ).commutant ≠ M (D t)}.Countable := by
    refine Dual.countable_exception q ?_ ?_ ?_ ?_
    · intro t ht
      unfold D
      rw [pull_diff c (hr.trans ht),move_disk c (hr.trans ht)]
      exact isBounded_ball.subset sdiff_subset
    · intro t ht
      unfold D
      rw [move_eq c (hr.trans ht)]
      exact (isOpen_ball.sdiff isClosed_closure).preimage (Homeomorph.continuous _)
    · intro t ht
      exact pull_nonempty c (hr.trans ht) (room hr (by rwa [dist_self,add_zero]))
    · intro s hs t ht h
      unfold D
      rw [pull_diff c (hr.trans ht),pull_diff c (hr.trans hs)]
      exact strict_difference (by rw [move_disk c (hr.trans hs)]; exact isOpen_ball)
        (moving_strict c (hr.trans hs) h)
        (fixed_strict (by rwa [dist_self]) (hr.trans hs) h)
  refine hh.mono ?_
  rintro t ⟨ht,he⟩
  refine ⟨ht.1,fun hu => he ?_⟩
  have hw : Seamless M := ⟨q.planar,q.circles⟩
  have hs : 0 < 1+t := by linarith only [ht.1,hr]
  have hR : 0 < R := by linarith only [ht.1,ht.2,hr,(dist_nonneg : 0 ≤ dist c p)]
  apply (outer (zoom_acts q hd c hs) isOpen_ball isBounded_ball (isOpen_ball.sdiff isClosed_closure)
    (isBounded_ball.subset sdiff_subset)).mp
  change ExteriorExact M (move c t ⁻¹' ball p R) (D t)
  refine Cell.exterior_exact hw ?_ ?_ ?_ hu
  · rw [move_fixed c p (hr.trans ht.1)]
    exact isOpen_ball
  · rw [move_fixed c p (hr.trans ht.1)]
    exact Cell.disk hw _ (div_pos hR hs)
  intro z hz
  have h : move c t z ∈ ball c t := hz.1
  exact mem_ball.mpr (by linarith only [dist_triangle (move c t z) c p,ht.2,mem_ball.mp h])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Radius
