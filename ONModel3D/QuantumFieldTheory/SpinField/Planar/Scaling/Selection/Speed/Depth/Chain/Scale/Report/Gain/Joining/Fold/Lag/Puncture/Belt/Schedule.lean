module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Belt.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fix the excluded scale before increasing the observation depth. The radius at infinity fits every terminal box and every near region contains its central cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt

open Critical Network Real Filter
open Contact (Words)
open Magnetic.Word.Geometry (Ready)
open Network.Flow.Mark (Book)
open Meet (depth window PositiveScale)
open Density.Transfer (extent)
open Survey (Index)
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {σ : ℝ} {b₀ j D s : ℕ}

def outer (F : Flow.Frame κ) (j : ℕ) (σ W : ℝ) := F.period^j * exp (σ*W)

theorem shift (F : Flow.Frame κ) (j : ℕ) (σ W E : ℝ) :
    outer F j σ W = F.period^j * exp (E*W) * exp ((σ-E)*W) := by
  rw [outer,mul_assoc,← exp_add,show E*W+(σ-E)*W = σ*W by ring]

theorem limit (h : log F.period < b₀) (W : ℝ) (hW : 0 ≤ W)
    (hd : σ/(b₀-log F.period) ≤ D) (hj : D*W ≤ (j:ℝ)) :
    outer F j σ W ≤ extent b₀ j := by
  have he := sub_pos.mpr h
  have h₁ := (div_le_iff₀ he).mp hd
  have h₂ := mul_le_mul_of_nonneg_right hj he.le
  refine le_trans ?_ (Nat.le_ceil _)
  rw [outer,← exp_log F.period_pos,← exp_natCast_mul,← exp_add,exp_le_exp]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hW]

theorem central (W C : ℝ) (hW : 0 ≤ W)
    (hd : (C+σ)/log F.period ≤ D) (hj : D*W ≤ (j:ℝ)) {d : ℕ}
    (hh : F.period^j * exp (-C*W) ≤ d) :
    1 ≤ d * exp (-σ*W) := by
  have he := log_pos F.period_gt
  have h₁ := (div_le_iff₀ he).mp hd
  have h₂ := mul_le_mul_of_nonneg_right hj he.le
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh (exp_pos _).le)
  rw [← exp_log F.period_pos,← exp_natCast_mul,← exp_add,← exp_add,one_le_exp_iff]
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hW]

theorem late (hw : PositiveScale l w) (hτ : b.unit.val ≤ 1)
    (h : log F.period < b₀) (hσ : 0 < σ) (g B : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ᶠ s in l,
      let j := depth w D s
      let W := window w s
      let δ := exp (-σ*W)
      let R := outer F j σ W
      (g:ℝ)*δ ≤ 1 ∧ δ ≤ 1/4 ∧ (2+11*F.period)*F.period^j ≤ R ∧
        R ≤ extent b₀ j ∧ 1 ≤ R ∧
        ∀ t : F.Tone, F.size t ≤ B*W → ∀ u, Ready ε t j u →
        ∀ i : Index (Contact.marks b t j u), 0 < ((Contact.marks b t j u).get i).2.1 →
          1 ≤ (((Contact.marks b t j u).get i).2.1:ℝ)*δ := by
  have hv := tendsto_exp_atTop.comp (hw.window_top.const_mul_atTop hσ)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (σ/(b₀-log F.period)),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((Tree.scope F*B+1+σ)/log F.period)]
    with D hd he
  filter_upwards [hw.large,hv.eventually_ge_atTop (g:ℝ),hv.eventually_ge_atTop 4,
    hv.eventually_ge_atTop (2+11*F.period),
    clearance (F := F) (ε := ε) hw hτ B] with s hs h₁ h₂ h₃ hc j W δ R
  have hW := zero_le_one.trans hs
  have hj := Meet.lower_depth w D s
  have hh : δ = (exp (σ*W))⁻¹ := by unfold δ; rw [neg_mul,exp_neg]
  refine ⟨?_,?_,?_,limit h W hW hd hj,?_,fun t ht u hu i hi =>
    central W _ hW he hj (hc j t ht u hu i hi)⟩
  · rw [hh,← div_eq_mul_inv,div_le_one (exp_pos _)]
    exact h₁
  · rw [hh,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₂
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h₃ (pow_pos F.period_pos _).le
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ F.period_gt.le)
    (one_le_exp (mul_nonneg hσ.le hW))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Belt
end
