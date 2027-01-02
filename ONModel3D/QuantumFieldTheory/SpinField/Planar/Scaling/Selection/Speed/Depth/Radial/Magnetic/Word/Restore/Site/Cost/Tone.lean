module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Cost.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Scope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The original tone already pays the integral up to its breadth. Beyond that scale one ball covers the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost

open MeasureTheory Set Metric Network
open QFTInfra.Foundation (Point radius)
open Network.Volume (balls mass density omega dist_center mass_finite omega_scale)
open scoped Classical

variable {I J : Type} {z : I → Point 2} {s : I → ℝ} {y : J → Point 2} {r : J → ℝ}
    {D H : ℝ}

variable {κ : Type} {F : Flow.Frame κ}

def charge (F : Flow.Frame κ) (D : ℝ) :=
  (Flow.gapRate F.ratio.val)⁻¹ + 8*Volume.unitVolume*Real.log D

theorem charge_pos (F : Flow.Frame κ) (hD : 1 ≤ D) : 0 < charge F D :=
  add_pos_of_pos_of_nonneg (inv_pos.mpr (Flow.gapRate_pos _))
    (mul_nonneg (mul_nonneg (by norm_num) Volume.unitVolume_pos.le) (Real.log_nonneg hD))

theorem tone (t : F.Tone) (hD : 1 ≤ D) :
    Flow.gaps t.val.val.2 D ≤ charge F D * F.size t := by
  let x := t.val.val.2
  let R := Flow.breadth F.ratio.val x
  let A := 8*Volume.unitVolume
  have hR : 1 ≤ R := t.val.property.2.1
  have hr : 0 < R := zero_lt_one.trans_le hR
  have ha : 0 ≤ A := mul_nonneg (by norm_num) Volume.unitVolume_pos.le
  have h₀ : Flow.gaps x R ≤ (Flow.gapRate F.ratio.val)⁻¹ * F.size t := by
    rw [le_inv_mul_iff₀ (Flow.gapRate_pos _)]
    change _ ≤ (1 + Fintype.card (Fin t.val.val.1) + Flow.count x : ℝ) +
      Flow.gapRate F.ratio.val * Flow.gaps x R
    exact le_add_of_nonneg_left (by positivity)
  have h₁ : Flow.gaps x D ≤ Flow.gaps x R + A * Real.log D := by
    rcases le_total D R with h | h
    · exact (Flow.omega_mono (fun i => (x i).first_pos) h).trans
        (le_add_of_nonneg_right (mul_nonneg ha (Real.log_nonneg hD)))
    exact (Flow.omega_beyond (fun i => (x i).first_pos)
      (Flow.distance_le_breadth F.ratio.val x) hr h).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hr.trans_le h) hr)
        (div_le_self (hr.le.trans h) hR)) ha))
  rw [charge,add_mul]
  exact h₁.trans (add_le_add h₀
    (le_mul_of_one_le_right (mul_nonneg ha (Real.log_nonneg hD)) (Flow.expense_nonneg _ _)))

def origin (t : F.Tone) (a : ℝ) (u : Point 2) (i : Fin t.val.val.1) :=
  a • ((t.val.val.2 i).center - u)

def start (t : F.Tone) (a : ℝ) (i : Fin t.val.val.1) := a*(t.val.val.2 i).first

theorem scaled (t : F.Tone) {a : ℝ} (ha : 0 < a) (u : Point 2) (hD : 1 ≤ D) :
    omega (origin t a u) (start t a) (a*D) ≤ charge F D * F.size t := by
  unfold origin start
  rw [Volume.omega_scale _ _ ha (zero_le_one.trans hD)]
  simp only [sub_eq_add_neg,Volume.omega_translate]
  exact tone t hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Cost
end
