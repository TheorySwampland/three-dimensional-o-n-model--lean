module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Implicit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith

/-! A sufficiently high iterate contracts in the original Banach norm.
Strict differentiation of the joint map gives a common neighborhood
for nearby real parameters, without compactness of the report ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Filter
open scoped Topology NNReal

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {G : X → E → E}
    {o : X} {s : Set E} {L : E →L[ℝ] ℝ} {ε : ℝ} {y : E}

private theorem analytic_iterates (hf : G o y = y)
    (hg : AnalyticAt ℝ (fun p : X × E => G p.1 p.2) (o,y)) (n : ℕ) :
    AnalyticAt ℝ (fun p : X × E => (G p.1)^[n] p.2) (o,y) := by
  induction n with
  | zero => exact analyticAt_snd
  | succ n ih =>
    have he : (o,(G o)^[n] y) = (o,y) := Prod.ext rfl (Function.IsFixedPt.iterate hf n)
    simp only [Function.iterate_succ_apply']
    exact hg.comp_of_eq (analyticAt_fst.prod ih) he

private theorem fiber_half {H : X × E → E} (ha : AnalyticAt ℝ H (o,y))
    (hd : ∀ᶠ z in 𝓝 y, ‖H (o,z) - H (o,y)‖ ≤ 1/4 * ‖z-y‖) :
    ∃ S ∈ 𝓝 (o,y), ∀ x z w, (x,z) ∈ S → (x,w) ∈ S →
      ‖H (x,z) - H (x,w)‖ ≤ 1/2 * ‖z-w‖ := by
  let T := fderiv ℝ H (o,y)
  let B := T.comp (ContinuousLinearMap.inr ℝ X E)
  have hB : HasFDerivAt (fun z => H (o,z)) B y :=
    ha.differentiableAt.hasFDerivAt.comp y (hasFDerivAt_prodMk_right o y)
  have hb : ‖B‖ ≤ 1/4 := hB.le_of_lip' (by norm_num) hd
  obtain ⟨S,hS,h⟩ := ha.hasStrictFDerivAt.approximates_deriv_on_nhds
    (c := ⟨1/4,by norm_num⟩) (.inr (by change (0:ℝ) < 1/4; norm_num))
  refine ⟨S,hS,fun x z w hz hw => ?_⟩
  have he : (x,z) - (x,w) = ((0 : X),z-w) := Prod.ext (sub_self _) rfl
  have hv := h (x,z) hz (x,w) hw
  rw [he,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _)] at hv
  change ‖H (x,z) - H (x,w) - B (z-w)‖ ≤ 1/4 * ‖z-w‖ at hv
  have hu := (B.le_opNorm (z-w)).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  linarith [norm_sub_norm_le (H (x,z) - H (x,w)) (B (z-w))]

theorem Contract.block (h : Contract (G o) s L ε) (hy : y ∈ s) (hf : G o y = y)
    (hg : AnalyticAt ℝ (fun p : X × E => G p.1 p.2) (o,y)) :
    ∃ N : ℕ, 0 < N ∧ ∃ S ∈ 𝓝 (o,y), ∀ x z w, (x,z) ∈ S → (x,w) ∈ S →
      ‖(G x)^[N] z - (G x)^[N] w‖ ≤ 1/2 * ‖z-w‖ := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1:ℝ)/2)
    (by norm_num)).const_mul ((‖L‖+ε)/ε)
  rw [mul_zero] at ht
  obtain ⟨N,hN,hn⟩ := ((eventually_gt_atTop 0).and
    (ht.eventually_le_const (by norm_num : (0:ℝ) < 1/4))).exists
  refine ⟨N,hN,fiber_half (analytic_iterates hf hg N) ?_⟩
  have hi : s ∈ 𝓝 y := hf ▸ h.inside y hy
  filter_upwards [hi] with z hz using
    (h.decay hz hy N).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
