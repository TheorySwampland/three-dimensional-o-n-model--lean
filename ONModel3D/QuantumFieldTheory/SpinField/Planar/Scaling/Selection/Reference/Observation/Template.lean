module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Dual
import Mathlib.Tactic.Positivity

/-! A fixed finite family of templates works on open sets of pairing
matrices. Thus local cells may be approximated with a common
sine parameter at every grid size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation

open Finset Filter
open NonGaussian.Pairing (IntegrableWords)
open scoped Topology

variable {I : Type*} [Fintype I] [DecidableEq I]

def expense (ε : ℝ) (v : I → List (SpinTest 2)) (A : Matrix I I ℝ) :=
  ∑ j, ∑ i, |A i j| * ε⁻¹ ^ (v i).length

def region (ε C : ℝ) (v : I → List (SpinTest 2)) : Set (Matrix I I ℝ) :=
  {A | IsUnit A.det ∧ expense ε v A⁻¹ < C}

theorem nearby {A : Matrix I I ℝ} (ha : IsUnit A.det) {ε C : ℝ} (v : I → List (SpinTest 2))
    (hc : expense ε v A⁻¹ < C) : region ε C v ∈ 𝓝 A := by
  have hi : ContinuousAt Inv.inv A := continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ha.ne_zero)
  have he : Continuous (expense ε v) :=
    continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun i _ =>
      (continuous_apply_apply i _).abs.mul continuous_const
  have hd : ∀ᶠ M : Matrix I I ℝ in 𝓝 A, M.det ≠ 0 :=
    continuous_id.matrix_det.continuousAt.eventually_ne ha.ne_zero
  filter_upwards [hd, (he.continuousAt.comp hi).eventually_lt_const hc] with M hm hn
  exact ⟨isUnit_iff_ne_zero.mpr hm, hn⟩

theorem template {J : Type*} [Fintype J] {μ : FieldLaw 2} (h : IntegrableWords μ)
    (U V : J → I → List (SpinTest 2)) (h0 : ∀ j, (matrix μ (U j) (V j) 0).det ≠ 0)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε < δ ∧ ∃ C > 0, ∀ j,
      region ε C (V j) ∈ 𝓝 (matrix μ (U j) (V j) ε) := by
  obtain ⟨ε,he,hd',hi⟩ := common h U V h0 hd
  let a (j : J) := expense ε (V j) (matrix μ (U j) (V j) ε)⁻¹
  have hn (j : J) : 0 ≤ a j := by unfold a expense; positivity
  have hs : 0 ≤ ∑ j, a j := sum_nonneg fun j _ => hn j
  refine ⟨ε,he,hd',1 + ∑ j, a j,by positivity,fun j => nearby (hi j) (V j) ?_⟩
  exact (single_le_sum (f := a) (fun k _ => hn k) (mem_univ j)).trans_lt
    (lt_add_of_pos_left _ one_pos)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation
