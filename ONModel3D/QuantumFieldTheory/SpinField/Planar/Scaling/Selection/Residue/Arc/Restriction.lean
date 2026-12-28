module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! The absolute majorant and the differentiated equations descend
through the same contraction of the table space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

variable {ι T E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : ι → (ι →₀ ℕ) → T} {α : ι →₀ ℕ} {r : ℝ}
    {φ : (ι → ℝ) → E} {Z : (ι → ℝ) → T} {W : (ι → ℝ) → E →L[ℝ] T}
    {R : T →L[ℝ] V}

theorem Convergent.restrict (hs : Convergent (form φ Z W) C r)
    (hr : ‖R‖ ≤ 1) (hz : ∀ z, ‖z‖ ≤ r → DifferentiableAt ℝ Z z)
    (α : ι →₀ ℕ) :
    Convergent (form φ (R ∘ Z) (fun z => R.comp (W z))) (fun i β => R (C i β)) r ∧
    factor (fun i β => R (C i β)) r α 0 ≤ factor C r α 0 := by
  have hle (i : ι) (β : ι →₀ ℕ) :
      ‖R (C i β)‖ * r ^ β.degree ≤ ‖C i β‖ * r ^ β.degree :=
    mul_le_mul_of_nonneg_right ((R.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hr)) (pow_nonneg hs.radius.le _)
  have hsum (i : ι) : Summable (fun β : ι →₀ ℕ => ‖R (C i β)‖ * r ^ β.degree) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hs.radius.le _))
      (hle i) (hs.summable i)
  refine ⟨⟨hs.radius, hsum, ?_⟩, div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => (hsum i).tsum_le_tsum (hle i) (hs.summable i))
      (pow_nonneg hs.radius.le _)⟩
  intro i y hy
  have he := (R.comp_hasFDerivAt (hz y hy).hasFDerivAt).fderiv
  simpa only [form, he, sub_apply, ContinuousLinearMap.comp_apply, map_smul, map_sub]
    using R.hasSum (hs.expansion i y hy)

variable {X σ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter σ} {J : X →L[ℝ] E} {P : T →L[ℝ] E} {g : ι → (ι →₀ ℕ) → E}

theorem restrict_row (hs : Convergent (form φ Z W) C r)
    (ht : Reads l P J α C g) (hr : ‖R‖ ≤ 1) (hz : ∀ z, ‖z‖ ≤ r → DifferentiableAt ℝ Z z)
    (hP : ∃ Q : V →L[ℝ] E, Q.comp R = P) :
    ∃ Q C', Convergent (form φ (R ∘ Z) (fun z => R.comp (W z))) C' r ∧
      factor C' r α 0 ≤ factor C r α 0 ∧ Reads l Q J α C' g := by
  obtain ⟨Q, rfl⟩ := hP
  obtain ⟨hc, hb⟩ := hs.restrict hr hz α
  exact ⟨Q, _, hc, hb, ht.project⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
