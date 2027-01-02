module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Height
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The two-site geometry stays at unit diameter. Only the
logarithm of the common reference changes the diagram expense. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis

open Network Network.Flow Real
open Network.Volume (unitVolume unitVolume_pos)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {u v : ℤ} {A : ℝ}

theorem span (B : ℝ) {a : Spacing} (ha : a.val ≤ 1) (i : Fin 2) :
    Span B a.val 1 (4*(1*B^0)) (line a i) := by
  intro j
  have hh : a.val ≤ 4*(1*B^0) := by rw [pow_zero]; linarith only [ha]
  refine ⟨hh,Or.inl ⟨?_,(mul_one a.val).le⟩⟩
  change Fin 2 at j
  fin_cases j
  · exact (show radius (0:Point 2) = 0 by simp [radius]).trans_le zero_le_one
  exact (show radius (Pi.single 0 1 : Point 2) = 1 by simp [radius,Pi.single_apply]).le

theorem expense_le (F : Frame κ) (N : Tuning κ) (u v : ℤ) (i : Fin 2) :
    expense F.ratio.val (diagram F N u v i).2 ≤ Flow.overhead 2 (unit F N u v).val := by
  have ht : count (diagram F N u v i).2 = 0 :=
    Finset.sum_eq_zero fun _ _ => rfl
  have h := (span F.ratio.val (unit_le F N u v) i).expense_short F.ratio_ge
    (unit F N u v).property (unit_le F N u v) zero_lt_one (L := 2) le_rfl ht
  rw [Nat.cast_zero,zero_mul,add_zero] at h
  exact h

def cost (F : Frame κ) (N : Tuning κ) :=
  max 1 (max (length F N)
    (3 + unitVolume * log 8 + 4 * (unitVolume * (length F N + 3))))

theorem expense_window (F : Frame κ) (N : Tuning κ) (i : Fin 2)
    (hA : 1 ≤ A) (hu : |(u:ℝ)| ≤ A) (hv : |(v:ℝ)| ≤ A) :
    expense F.ratio.val (diagram F N u v i).2 ≤ cost F N * A := by
  have hl := (heights F N hA hu hv).1
  refine (expense_le F N u v i).trans ?_
  unfold Flow.overhead
  rw [Nat.cast_ofNat]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (zero_le_one.trans hA))
  have hg := mul_nonneg unitVolume_pos.le (log_nonneg (show (1:ℝ) ≤ 8 by norm_num))
  linarith only [hA,mul_le_mul_of_nonneg_left hl unitVolume_pos.le,
    le_mul_of_one_le_right unitVolume_pos.le hA,le_mul_of_one_le_right hg hA]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Axis
end
