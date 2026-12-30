module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Residual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Quadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Splitting off a prescribed commutant preparation costs arbitrarily
little relative entropy per unit of weight in the remaining component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear

open Filter MeasureTheory Set
open Level.Relative
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z Ω : H} {p q s t : ℝ}

variable {Y : H →L[ℂ] H}

private theorem norm_functional (hx : ‖x‖ = 1) (a : H →L[ℂ] H) :
    ‖expect x a‖ ≤ ‖star a x‖ := by
  rw [expect_apply,← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hx,mul_one])

private theorem difference (h : BinaryMix M p (1-p) (Y Ω) y Ω)
    (hY : Y ∈ M.commutant) (hp : p < 1/2) (a : H →L[ℂ] H) (ha : a ∈ M) :
    (expect y a).re - (expect Ω a).re ≤ 2*(1+‖Y‖)*p * ‖star a Ω‖ := by
  have he := congrArg Complex.re (h.state a ha)
  rw [Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at he
  have ha' := VonNeumannAlgebra.mem_commutant_iff.mp hY _ (star_mem ha)
  have hx : ‖expect (Y Ω) a‖ ≤ ‖Y‖ * ‖star a Ω‖ := by
    refine (norm_functional h.first a).trans ?_
    rw [← mul_apply_eq_comp,ha',mul_apply_eq_comp]
    exact Y.le_opNorm _
  have hd : (expect Ω a).re - (expect (Y Ω) a).re ≤ (1+‖Y‖) * ‖star a Ω‖ := by
    rw [← Complex.sub_re]
    refine (Complex.re_le_norm _).trans ((norm_sub_le ..).trans ?_)
    rw [add_mul,one_mul]
    exact add_le_add (norm_functional h.unit a) hx
  have h₁ := mul_le_mul_of_nonneg_left hd h.left.le
  have h₂ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*(1-p) by linarith only [hp])
    (show 0 ≤ p*((1+‖Y‖)*‖star a Ω‖) by exact mul_nonneg h.left.le (by positivity))
  apply le_of_mul_le_mul_left _ h.right
  linarith only [h₁,h₂,he]

theorem split_small (hΩ : ‖Ω‖ = 1) (hY : Y ∈ M.commutant) (hx : ‖Y Ω‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p q : ℝ, ∃ y, BinaryMix M p q (Y Ω) y Ω ∧ q * cost M y Ω ≤ p * ε := by
  let C := 2*(2*(1+‖Y‖))^2*(-Real.log (1/2))
  have ht : Tendsto (fun p : ℝ => p) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun p : ℝ => p * ‖Y‖^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const (‖Y‖^2)
  have hv : Tendsto (fun p : ℝ => p * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ht.mul_const C
  have hw : ∀ᶠ p in 𝓝[>] (0:ℝ), 0 < p := self_mem_nhdsWithin
  obtain ⟨p,hp,hl,hs,hb⟩ := (hw.and ((ht.eventually_lt_const one_half_pos).and
      ((hu.eventually_lt_const one_pos).and (hv.eventually_lt_const hε)))).exists
  obtain ⟨y,h⟩ := split_vacuum hΩ hY hx hp (by linarith only [hl]) hs.le
  refine ⟨p,1-p,y,h,?_⟩
  have hd := quadratic h.second hΩ h.flip.finite.1 (difference h hY hl)
  have hn : 0 ≤ cost M y Ω := relative_nonneg M h.second hΩ
  calc
    _ ≤ cost M y Ω := mul_le_of_le_one_left hn (sub_le_self _ hp.le)
    _ ≤ p * (p*C) := hd.trans_eq (by unfold C; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hb.le hp.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear
