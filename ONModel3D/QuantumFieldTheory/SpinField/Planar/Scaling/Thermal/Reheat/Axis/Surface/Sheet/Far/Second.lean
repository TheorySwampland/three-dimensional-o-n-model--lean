module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Small
import Mathlib.Tactic.Linarith

/-! Local predictions at two different centres. The exact observations
can meet either region. Their contribution is counted by the distance
from each endpoint to the nearest observed spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum twoPoint)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites through_add_real)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label truth sites)
open Equator.Prior.Sheet (Thin window window_core cube_mono)
open Detect (Row Coupling coupling_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β C D E γ N M H Q : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {r n m : ℕ} {c d : Site} {Λ S U V : Finset Site} {L R : Panel}

variable {K : Type} [Fintype K]
open Detect.Window.Bridge (room_estimate)

theorem second (a : Detect.Window.Bridge.Calibration β μ D C γ) (s : Scale D C γ N M m)
    (hr : 1 ≤ r) (hn : 2*r ≤ n) (hmass : (r:ℝ) * Thermal.m β ≤ 1 ∨ r = 1)
    (hl : move c (box (4*r)) ⊆ Λ) (hu : move d (box (4*r)) ⊆ Λ)
    (A : Channel ↥Λ K) (hA : ∀ k, 0 ≤ A.amp k) (hh : 1 ≤ H) (S : Finset Site)
    (he : ∀ z, A.price z ≤ 6 * M * D^2 / (((r:ℝ)+1)^3 * (D * Equator.Window.Prediction.magnetic μ r)^2))
    (x y : ↥Λ) (hx : x.val ∈ move c (box (2*r))) (hy : y.val ∈ move d (box (2*r)))
    (hxy : ((r+n:ℕ):ℝ) < dist x.val y.val) (i j : Fin 2) :
    A.moment (freeGraph a.free.pos.le Λ) (observedSites Λ S) i j x y 2 ≤
      (256 * expense C m ^ 2) * ((D * Equator.Window.Prediction.magnetic μ r)^2)^2 * risk r S H
        (fun _ _ => Real.exp (-(n:ℝ)*Thermal.m β)) x.val y.val := by
  have hm : 2 ≤ m := by
    exact_mod_cast (show (2:ℝ) ≤ m by linarith only [s.large,s.radius])
  obtain ⟨hb,hf⟩ := normalized a.free a.one a.constant hm s.cost hr S x y hxy
  have hX := root_one hr S x.val
  have hY := root_one hr S y.val
  rw [risk]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hf (by positivity)) le_rfl) (by positivity))
  rcases hmass with hmass | rfl
  case inr => exact unit_second a hm A hh S x y i j hb
  obtain ⟨G,hG,ha,hGr⟩ := a.window r hmass
  rw [← hGr] at hb he ⊢
  by_cases hs : x ∈ observedSites Λ S ∨ y ∈ observedSites Λ S
  · have hz := (Channel.fraction_bounds _ (observedSites Λ S) x y hb).1
    simp only [Channel.moment,A.cov_zero _ _ _ _ i j hs,abs_zero,zero_pow (by decide : 2 ≠ 0),
      integral_zero]
    positivity
  have hax : x.val ∉ S := fun h => hs (.inl ((mem_observedSites Λ S x).mpr h))
  have hby : y.val ∉ S := fun h => hs (.inr ((mem_observedSites Λ S y).mpr h))
  let X := move x.val (box (room r m S x.val))
  let Y := move y.val (box (room r m S y.val))
  let T := Bridge.outside Λ X Y
  have hsep : (room r m S x.val:ℝ) + 1 + room r m S y.val < dist x.val y.val := by
    refine lt_of_le_of_lt ?_ hxy
    exact_mod_cast (show room r m S x.val + 1 + room r m S y.val ≤ r+n by
      have := room_le r m S x.val
      have := room_le r m S y.val
      omega)
  have ht : observedSites Λ S ⊆ T := outside_subset (room_free hr hm hax) (room_free hr hm hby)
  have hd : Split (freeGraph a.free.pos.le Λ) T (observedSites Λ X) :=
    split_cubes _ Λ (fun _ h _ h' => apart hsep h h')
  have huh : x ∈ observedSites Λ X := (mem_observedSites ..).mpr (center_mem ..)
  have hw : y ∉ observedSites Λ X := fun h => by
    have hh' := apart hsep ((mem_observedSites ..).mp h) (center_mem ..)
    exact hh'.not_ge (by rw [dist_self]; exact zero_le_one)
  have hg : β ∈ Set.Icc 0 NonGaussian.betaChi := ⟨a.free.pos.le,a.free.le⟩
  have hE : 0 ≤ 6 * M * D^2 := by have := s.price; positivity
  refine A.observed_bound _ _ ht hd huh hw (sq_pos_of_pos (hG.pos r))
    (expense_one hG.one hm) hX hY hh hb le_rfl ?_ ?_
  · exact room_estimate hg hG ha A T hA hE he hr hm s.small hax hx hl
      (fun _ hz => (mem_filter.mp hz).2.1) i
  exact room_estimate hg hG ha A T hA hE he hr hm s.small hby hy hu
    (fun _ hz => (mem_filter.mp hz).2.2) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far
end
