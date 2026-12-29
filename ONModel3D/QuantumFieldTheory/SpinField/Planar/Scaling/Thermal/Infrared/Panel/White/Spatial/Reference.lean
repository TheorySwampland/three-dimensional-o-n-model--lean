module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Spatial
import ONModel3D.StatisticalMechanics.LayerBridge.Update
import Mathlib.Tactic.Linarith

/-! The center of the square-root distance can be changed from
the finite free law to the full law by one deletion estimate.
Only an observable on the local wall is compared. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open Equator.Window.Ramp.Budget.Trial.Relay (Distance)
open Equator.Window.Ramp.Budget.Trial.Relay.Angle (Invariant)
open Equator.Window.Ramp.Budget.Trial.Relay.Collar (Dominates)

theorem full_first (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Length.Band) (i : Distance) {r n : ℕ} {o x : Site},
      1 ≤ r → 2*r ≤ n → x ∈ move o (box n) →
      (∫ σ, i.score b (XY.freeState b) (move o (box (2*n))) (move x (box r)) σ
        ∂(reference b n o).toMeasure) ≤ K *
      ∫ σ, i.score b (reference b n o) (move o (box (2*n))) (move x (box r)) σ
        ∂(reference b n o).toMeasure := by
  obtain ⟨M,hM,h⟩ := domination ht
  refine ⟨2*(1+M),by linarith,?_⟩
  intro b i r n o x hr hn hx
  let f := i.score b (reference b n o) (move o (box (2*n))) (move x (box r))
  have hc : Continuous f := i.continuous_score _ _ _ _
  have hy := Distance.inner hn hx
  have hs : neighborhood (move o (box (2*n))) ⊆ move o (box (32*n)) :=
    (Prediction.surround o _).trans
      (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  have hl : DependsOn f (move o (box (32*n)) : Set Site) :=
    fun _ _ he => i.score_boundary _ _ hy (fun j hj => he j (hs (Finset.mem_sdiff.mp hj).1))
  have hu := h b o n (by omega) f hc (i.score_nonneg _ _ _ _) hl
  have hν := XY.freeState_free (Length.in_band b.property).1.le
  have ha := inRegion_of_gibbs (free_isGibbs hν)
  have hg := Prediction.gap_le.mpr hx
  have hs' : neighborhood (move x (box r)) ⊆ move o (box (128*n)) :=
    (Prediction.surround x _).trans (Prediction.move_inside (by omega))
  have hl' : Updates b (move x (box r)) (reference b n o) :=
    updates_iff.mpr (integral_resample_of_interior b hs' 0 XY.aligned)
  let a := ∫ τ, f τ ∂(XY.freeState b).toMeasure
  have hbnd (σ) :
      i.score b (XY.freeState b) (move o (box (2*n))) (move x (box r)) σ ≤ 2 * (f σ + a) :=
    i.score_centered hl'.window (ha _ _ le_rfl).window (Invariant.full hν _)
      (ha _ _ le_rfl) σ
  have hi := hc.integrable_of_hasCompactSupport (μ := (reference b n o).toMeasure)
    (.of_compactSpace _)
  refine (integral_mono ((i.continuous_score _ _ _ _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hi.add (integrable_const a)).const_mul 2) hbnd).trans ?_
  rw [integral_const_mul,integral_add' hi (integrable_const a),integral_const,
    probReal_univ,one_smul]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) zero_le_two).trans_eq
    (by unfold f; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference
