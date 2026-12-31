module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Denominator

/-! Keep the original bounded table space for compensated ladders.
The extra power in each coefficient restores the larger spectral
radius exactly when the compensation is removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow Network.Flow.Slot

variable {κ : Type} (F : Frame κ) {γ a : ℝ}

def rung (a : ℝ) (n : ℕ) : ℝ := F.rung n * a^n

theorem rung_succ (a : ℝ) (n : ℕ) :
    rung F a (n+1) = 4^n * (a*F.ratio.val^3)^(n+1) := by
  rw [rung,Frame.rung,pow_mul,mul_pow]
  ring

theorem discount_rung (a γ : ℝ) (n : ℕ) :
    discount F γ n * rung F a (n+1) = (a*γ)^(n+1) := by
  have hb : 0 < F.ratio.val := F.ratio.property
  have hr : F.rung (n+1) ≠ 0 := by rw [Frame.rung]; positivity
  rw [discount,rung,← mul_assoc,div_mul_cancel₀ _ hr,mul_pow,mul_comm]

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

theorem denominator_eq (hγ : 0 ≤ γ) (hl : γ ≤ F.ratio.val^3) (v : ListTable κ)
    {C : Block κ} {A : ℕ → Block κ} (hC : atLevel 0 v = C)
    (hA : ∀ n, atLevel (n+1) v = rung F a (n+1) • A n) :
    denominator F γ v = Line.move 0 C - series (a*γ) A := by
  have hs := (ContinuousLinearMap.apply ℝ (Transfer κ) v).hasSum (term_summable F hγ hl).hasSum
  rw [denominator,_root_.sub_apply,ContinuousLinearMap.comp_apply,hC,series]
  refine congrArg (Line.move 0 C - ·) (HasSum.tsum_eq (hs.congr_fun fun n => ?_)).symm
  change _ = term F γ n v
  rw [term,_root_.smul_apply,ContinuousLinearMap.comp_apply,hA,← map_smul,smul_smul,
    discount_rung]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {t : H →L[ℝ] H} {f : (κ → ℝ) →L[ℝ] H} {g : H →L[ℝ] κ → ℝ}
    {D : Block κ} {L : ℝ}

theorem unit (hγ : 0 < γ) (hl : γ ≤ F.ratio.val^3) (ha : 0 < a) (hL : a*γ ≤ L)
    (v : ListTable κ) (hC : atLevel 0 v = g.comp f)
    (hA : ∀ n, atLevel (n+1) v = rung F a (n+1) • marked t f g D n)
    (hc : Network.Flow.Control t f g D L) (ht : IsUnit (1 - Line.move 1 ((a*γ) • t))) :
    IsUnit (denominator F γ v) := by
  rw [denominator_eq F hγ.le hl v hC hA]
  exact core_unit hc (mul_pos ha hγ).le hL ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
