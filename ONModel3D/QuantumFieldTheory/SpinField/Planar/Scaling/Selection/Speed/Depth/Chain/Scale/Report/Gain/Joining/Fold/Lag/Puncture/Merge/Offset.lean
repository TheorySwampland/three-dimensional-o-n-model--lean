module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Enclosure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix the aperture before increasing the observation depth. The physical ruler then exceeds a common exponential in that depth, while the allowed directed offset can meet every fixed relative separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Filter Finset
open Real (exp)
open scoped Classical Topology

variable {j k P M : ℕ} {α ε H δ E : ℝ}

open Network
open Meet (PositiveScale window depth)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Survey (Index)

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {l : Filter ℕ} {w : ℕ → ℝ} {σ : ℝ}

theorem ruler (hw : PositiveScale l w) (hτ : b.unit.val ≤ 1) (B : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ s in l, let j := depth w D s
      ∀ t : F.Tone, F.size t ≤ B * window w s → ∀ u, Ready ε t j u →
      ∀ i : Index (Contact.marks b t j u), 0 < ((Contact.marks b t j u).get i).2.1 →
        exp (Real.log F.period/2*j) ≤ (((Contact.marks b t j u).get i).2.1:ℝ) := by
  have hp := half_pos (Real.log_pos F.period_gt)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    ((Tree.scope F*B+1)/(Real.log F.period/2))] with D hd
  filter_upwards [hw.large,clearance (F := F) (ε := ε) hw hτ B] with s hw₀ hh
  intro j t ht u hu i hi
  refine le_trans ?_ (hh j t ht u hu i hi)
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hd) (zero_le_one.trans hw₀)
  have hx : D * window w s ≤ j := Meet.lower_depth w D s
  conv_rhs => rw [← Real.exp_log F.period_pos,← Real.exp_natCast_mul,← Real.exp_add]
  rw [Real.exp_le_exp]
  linarith only [h,mul_le_mul_of_nonneg_right hx hp.le]

theorem offset (hw : PositiveScale l w) (hσ : 0 < σ) (g : ℕ) (C : ℝ) :
    ∀ᶠ s in l, (g:ℝ)*exp (-σ*window w s) < 3 ∧
      ∀ d : ℕ, ∀ v : Site, ‖v‖ ≤ d * exp (-σ*window w s) →
        ‖v‖ ≤ d ∧ C * ‖v‖ ≤ d := by
  have ht := Real.tendsto_exp_atTop.comp (hw.window_top.const_mul_atTop hσ)
  filter_upwards [ht.eventually_ge_atTop (g:ℝ),ht.eventually_ge_atTop C,
    ht.eventually_ge_atTop 1] with s hg hc h₁
  rw [neg_mul,Real.exp_neg]
  constructor
  · rw [← div_eq_mul_inv]
    exact ((div_le_one (Real.exp_pos _)).mpr hg).trans_lt (by norm_num)
  intro d v hv
  rw [← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hv
  exact ⟨(le_mul_of_one_le_right (norm_nonneg _) h₁).trans hv,
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ((mul_comm ..).le.trans hv)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
