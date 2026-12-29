module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Selection.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Draw
import Mathlib.Tactic.Positivity

/-! An unpublished block draw is uniform after fixing every other
coordinate. On projection to prescribed physical centers this gives
an upper bound even for impossible requests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset MeasureTheory
open Equator.Window.Ramp.Budget.Plan
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {U : Finset Site}

open Geometry
open NonGaussian.Encounter (cube_card)

variable {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

theorem location_injective (ω : t.Ω U) : Function.Injective (location t.r ω) := by
  intro a b he
  exact Subtype.ext ((location_block t.size.positive t.size.side_pos ω a).symm.trans
    ((congrArg (cell (t.r*t.k)) he).trans (location_block t.size.positive t.size.side_pos ω b)))

theorem redraw_location {H : t.Ω U → ℝ}
    (hh : ∀ ω q, H (redraw b ω q) = H ω) (hn : ∀ ω, 0 ≤ H ω) (x : Site) :
    (∫ ω, H ω * (if location t.r ω b = x then (1:ℝ) else 0) ∂(t.law U).toMeasure) ≤
      (∫ ω, H ω ∂(t.law U).toMeasure) * (1 / (t.k:ℝ)^3) := by
  have hm (ω : t.Ω U) : H ω * (if location t.r ω b = x then (1:ℝ) else 0) ≤
      H ω * (if (ω.2 b).val = cell t.r x then 1 else 0) := by
    refine mul_le_mul_of_nonneg_left ?_ (hn ω)
    by_cases he : location t.r ω b = x
    · rw [ite_eq_left he,← he,location_cell t.size.positive,ite_eq_left rfl]
    rw [ite_eq_right he]
    split <;> norm_num
  refine (integral_mono .of_finite .of_finite hm).trans ?_
  have ha := draw_average t.size.side_pos b H hh
    (fun y => if y = cell t.r x then (1:ℝ) else 0)
  change (∫ ω, H ω * (if (ω.2 b).val = cell t.r x then (1:ℝ) else 0)
    ∂(Geometry.law t.size.side_pos (t.B U)).toMeasure) ≤ _
  refine ha.le.trans (mul_le_mul_of_nonneg_left ?_ (integral_nonneg hn))
  rw [choices,cube_card,Nat.cast_pow,sum_ite_eq']
  exact div_le_div_of_nonneg_right (by split <;> norm_num) (by positivity)

theorem joint_location (S : Finset ↥(t.B U)) (y : ↥(t.B U) → Site) :
    (t.law U).toMeasure.real {ω | ∀ a ∈ S, location t.r ω a = y a} ≤
      ∏ _a ∈ S, 1 / (t.k:ℝ)^3 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert b S hb ih =>
    let E : Set (t.Ω U) := {ω | ∀ a ∈ S, location t.r ω a = y a}
    have hh (ω : t.Ω U) (q : ↥(choices t.k b)) :
        E.indicator (1 : t.Ω U → ℝ) (redraw b ω q) = E.indicator (1 : t.Ω U → ℝ) ω := by
      have he : redraw b ω q ∈ E ↔ ω ∈ E := by
        unfold E
        simp only [Set.mem_ofPred_eq,location]
        exact forall_congr' fun a => forall_congr' fun ha => by
          rw [redraw_other ((show a ≠ b from fun he => hb (he ▸ ha)))]
      simp only [Set.indicator,he,Pi.one_apply]
    have he (ω : t.Ω U) :
        {ω : t.Ω U | ∀ a ∈ insert b S, location t.r ω a = y a}.indicator (1 : t.Ω U → ℝ) ω =
          E.indicator (1 : t.Ω U → ℝ) ω * (if location t.r ω b = y b then (1:ℝ) else 0) := by
      by_cases h : location t.r ω b = y b <;> simp [Set.indicator,E,h]
    have hl := t.redraw_location (H := E.indicator 1) hh
      (fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) (y b)
    rw [prod_insert hb,mul_comm,← integral_indicator_one (Set.to_countable _).measurableSet]
    simp_rw [he]
    rw [integral_indicator_one (Set.to_countable E).measurableSet] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right ih (by positivity))

theorem family_location {κ : Type} [Fintype κ] {g : κ → ↥(t.B U)} (hg : Function.Injective g)
    (y : κ → Site) :
    (t.law U).toMeasure.real {ω | ∀ a, location t.r ω (g a) = y a} ≤
      ∏ _a : κ, 1 / (t.k:ℝ)^3 := by
  classical
  have h := t.joint_location (univ.image g) (Function.extend g y 0)
  rw [prod_image hg.injOn] at h
  simpa only [hg.extend_apply,forall_mem_image,mem_univ,true_implies] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
