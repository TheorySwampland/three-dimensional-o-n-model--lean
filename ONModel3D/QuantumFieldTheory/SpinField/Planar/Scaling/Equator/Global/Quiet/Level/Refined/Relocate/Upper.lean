module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded family of spatial translations preserves the upper
density class with a common increase of the coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Relocate

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius Scales)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field.Annulus (moveEquiv)
open Disk (shiftKeeps)
open Inversion (denominator denominator_pos)
open scoped Topology ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ d A B : ℝ} {w : ℂ} {F : Point 2 → ℝ}
    {hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ}
    {X Y : Lp ℝ 2 Q.toMeasure}

def moved (w : ℂ) (F : Point 2 → ℝ) (x : Point 2) := F (x + planeLift w)

def coefficient (B A d : ℝ) := A * (2+B^2)^d

theorem future_iff (w : ℂ) (x : Point 2) : x + planeLift w ∈ future ↔ x ∈ future := by
  change 0 < x 0 + 0 ↔ 0 < x 0
  rw [add_zero]

theorem weight (hw : ‖w‖ ≤ B) (hd : 0 ≤ d) (x : Point 2) :
    Sphere.weight d (x + planeLift w) ≤ (2+B^2)^d * Sphere.weight d x := by
  have he : radius (planeLift w)^2 = ‖w‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [radius,Fin.sum_univ_succ,planeLift]
    rw [sq_sqrt (by positivity)]
    ring
  have h := Inversion.translate (x + planeLift w) (planeLift w)
  rw [add_sub_cancel_right,he] at h
  have hp := denominator_pos (x + planeLift w)
  have hq := denominator_pos x
  have hh : denominator x ≤ (2+B^2)*denominator (x + planeLift w) :=
    h.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hw 2) _) hp.le)
  change denominator (x + planeLift w)^(-d) ≤ (2+B^2)^d * denominator x^(-d)
  rw [rpow_neg hp.le,rpow_neg hq.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hq _),
    inv_mul_eq_div,div_le_iff₀ (rpow_pos_of_pos hp _),← mul_rpow (by positivity) hp.le]
  exact rpow_le_rpow hq.le hh hd

theorem upper (hw : ‖w‖ ≤ B) (hd : 0 ≤ d) (h : Upper d A F) (hA : 0 ≤ A) :
    Upper d (coefficient B A d) (moved w F) where
  smooth := h.smooth.comp (contDiffOn_id.add contDiffOn_const) (fun x => (future_iff w x).mpr)
  nonneg x := h.nonneg _
  le x := by
    rw [coefficient,mul_assoc]
    exact (h.le _).trans (mul_le_mul_of_nonneg_left (weight hw hd x) hA)

def shift (w : ℂ) (f : RealTest) : RealTest := SchwartzMap.compSubConstCLM ℝ (-planeLift w) f

theorem shift_apply (w : ℂ) (f : RealTest) (x : Point 2) :
    shift w f x = f (x + planeLift w) := by
  rw [shift,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add]

theorem exhaust (hw : ‖w‖ ≤ B) (hd : 0 ≤ 3-Δ) (h : Upper (3-Δ) A F) (hA : 0 ≤ A) :
    Exhausts Δ (coefficient B A (3-Δ)) (fun n => shift w (h.cut n))
      (future.indicator (moved w F)) where
  window n := ⟨(h.exhaust.window n).1.comp_homeomorph (Homeomorph.subRight (-planeLift w)),
    fun x => (h.exhaust.window n).2 _⟩
  le n x := by
    rw [shift_apply,coefficient,mul_assoc]
    exact (h.exhaust.le n _).trans (mul_le_mul_of_nonneg_left (weight hw hd x) hA)
  tendsto x := by
    have he : future.indicator (moved w F) x = future.indicator F (x + planeLift w) := by
      by_cases hx : x ∈ future
      · rw [indicator_of_mem hx,indicator_of_mem ((future_iff w x).mpr hx)]
        rfl
      rw [indicator_of_notMem hx,indicator_of_notMem (mt (future_iff w x).mp hx)]
    simp only [he,shift_apply]
    exact h.exhaust.tendsto _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Relocate
