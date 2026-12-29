module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Track
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Annular projection at the last scale pays for one radius
ratio of two. All earlier scales are propagated exactly, so this
factor is independent of the depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (flow UnitRadius flow_mul)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {r R t : Spacing} {Δ α : ℝ} {X Z : Field 2 → ℝ}

def Fades (s : Radial.System Q Δ) (h : Local r X) (α : ℝ) : Prop :=
  ∀ u, UnitRadius u →
    ‖flow (magneticExtension (normalizedKernel Q)) Δ u (h.read s)‖ ≤
      u^α * lpNorm X 2 (normalizedLaw Q).toMeasure

variable {s : Radial.System Q Δ} {h : Local r X}

theorem High.fades (hh : High s h) (hg : Gap s α) : Fades s h α := by
  intro u hu
  refine (Multiple.Expansion.orthogonal_decay s.geometry.conformal s.geometry.bounded
    ((by norm_num : (0:ℝ) ≤ 3).trans hg.1.le) hu ?_).trans
      (mul_le_mul_of_nonneg_left (h.read_norm s) (Real.rpow_nonneg hu.1.le _))
  rw [hg.2]
  exact hh

theorem Prediction.flow_bound (hy : Prediction (normalizedLaw Q) R X Z) (h : Local r X)
    (s : Radial.System Q Δ) (hr : r.val = R.val/2 * t.val) (ht : t.val ≤ 1) :
    lpNorm Z 2 (normalizedLaw Q).toMeasure ≤
      ‖flow (magneticExtension (normalizedKernel Q)) Δ t.val (h.read s)‖ := by
  let d : Spacing := ⟨R.val/2,half_pos R.property⟩
  let F := (hy.local.vector s).val
  have ho : F ∈ Radial.exterior s 0 d :=
    outer s (U := band 0 R.val) (fun _ hu => hu.1) (hy.local.mem _ 2) hy.annular
  have hd := Radial.crossed s 0 (R := d) hr ht (h.vector s) ⟨F,ho⟩
  let v := flow (magneticExtension (normalizedKernel Q)) Δ t.val (h.read s)
  have he : ‖F‖ ^ 2 ≤ ‖v‖ * ‖F‖ := by
    refine (hy.inner_self h s).symm.le.trans (hd.le.trans ?_)
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (Radial.outward_norm s 0 d ⟨F,ho⟩) (norm_nonneg _))
  rw [← toReal_eLpNorm,← Lp.norm_toLp _ (hy.local.mem (normalizedLaw Q) 2)]
  rcases (norm_nonneg F).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (norm_nonneg _)
  rw [sq] at he
  exact le_of_mul_le_mul_right he hp

variable {m : ℕ} {Y : ℕ → Field 2 → ℝ}

def double (m : ℕ) : Spacing :=
  ⟨2*(fraction m).val,mul_pos two_pos (fraction m).property⟩

theorem double_small (hm : 2 < (width m:ℝ)) : (double m).val < 1 := by
  change 2*(fraction m).val < 1
  linarith only [fraction_small hm]

theorem shrink_double (R : Spacing) (m : ℕ) :
    (shrink R m).val = R.val/2 * (double m).val := by
  change R.val * (fraction m).val = R.val/2 * (2*(fraction m).val)
  ring

theorem Track.second (h : Track (normalizedLaw Q) Δ R m Y)
    (hs : Recovery.Separation.Conditional (normalizedLaw Q)
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (ha : 0 ≤ α) (hf : Fades s h.first α) (n : ℕ) :
    lpNorm (Y n) 2 (normalizedLaw Q).toMeasure ≤
      (2:ℝ)^α * (((fraction m).val^α)^n * lpNorm (Y 0) 2 (normalizedLaw Q).toMeasure) := by
  cases n with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_rpow (by norm_num) ha)
  | succ n =>
    have ht : UnitRadius (double m).val := ⟨(double m).property,(double_small h.wide).le⟩
    have hp := Multiple.Expansion.unit_pow (fraction_unit h.wide) n
    have h₂ : (h.scaled n).read s = (h.local n).read s :=
      (h.local n).read_scale s m (shrink_eq R m)
    refine ((h.next n).flow_bound (h.scaled n) s (shrink_double R m) ht.2).trans ?_
    rw [h₂,h.read s hs,flow_mul s.geometry.conformal s.geometry.bounded ht hp]
    refine (hf _ (ht.mul hp)).trans_eq ?_
    have he : (double m).val * (fraction m).val ^ n = 2 * (fraction m).val ^ (n+1) := by
      rw [pow_succ',← mul_assoc]
      rfl
    rw [he,Real.mul_rpow (by norm_num) (pow_nonneg (fraction m).property.le _),
      ← Real.rpow_natCast_mul (fraction m).property.le,mul_comm ((n+1:ℕ):ℝ) α,
      Real.rpow_mul_natCast (fraction m).property.le,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
