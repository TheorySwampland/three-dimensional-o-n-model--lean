module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Contact
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Identify the weighted coefficients of each analytic error by the
chain rule before taking the limit of the actual equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter
open scoped Topology

variable {ι X E T V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {φ : (ι → ℝ) → E} {Z : (ι → ℝ) → V} {P : V →L[ℝ] E}
    {w : ι → ℕ} {r : ℝ}

omit [DecidableEq ι] in
/-- The column is recentered at the base table. A constant offset has
no effect on the two differentiated equations. -/
theorem projected_derivative (hz : AnalyticAt ℝ Z 0)
    (he : φ =ᶠ[𝓝 0] fun z => P (Z z - Z 0)) :
    ∀ᶠ z in 𝓝 0, fderiv ℝ φ z = P.comp (fderiv ℝ Z z) := by
  filter_upwards [he.fderiv (𝕜 := ℝ), hz.eventually_analyticAt] with z hφ hZ
  rw [hφ]
  exact (P.hasFDerivAt.comp z (hZ.differentiableAt.hasFDerivAt.sub_const (Z 0))).fderiv

theorem Convergent.form_coeff {A : (ι → ℝ) → T} {W : (ι → ℝ) → E →L[ℝ] T}
    {C : ι → (ι →₀ ℕ) → T} (hs : Convergent (form φ A W) C r)
    (hw : ∀ i, 0 < w i) (v : ι → ℝ)
    (hz : AnalyticAt ℝ Z 0) (ha : AnalyticAt ℝ A 0)
    (hp : φ =ᶠ[𝓝 0] fun z => P (Z z - Z 0))
    {Y : ℕ → V} {u : ℕ → T} {B : ℕ → E →L[ℝ] T}
    (hY : Expands (Z ∘ powerArc w v) Y) (hu : Expands (A ∘ powerArc w v) u)
    (hB : Expands (W ∘ powerArc w v) B) :
    arc C w hw v = fun k => euler u k - coeffApply B (P ∘ euler Y) k := by
  have hb := hu.euler_deriv.sub (hB.apply (hY.euler_deriv.map P))
  apply (hs.arc_expansion hw v).unique hb
  have ht := (powerArc_analytic w v 0).continuousAt.tendsto
  rw [powerArc_zero hw] at ht
  filter_upwards [ht.eventually (projected_derivative hz hp),
    ht.eventually hz.eventually_analyticAt, ht.eventually ha.eventually_analyticAt] with t he h₁ h₂
  have hd := (powerArc_analytic w v t).differentiableAt
  simp only [Function.comp_apply]
  rw [fderiv_comp_deriv t h₁.differentiableAt hd, fderiv_comp_deriv t h₂.differentiableAt hd]
  simp only [form, sub_apply, he, ContinuousLinearMap.comp_apply, map_smul, smul_sub]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Only ordinary power series of the four reference functions are
read. No one-form or its derivative is part of this hypothesis. -/
structure OnArc {U : Type*} (a : ℝ → U) (Z : U → T) (f : U → X)
    (W : U → E →L[ℝ] T) (D : U → E →L[ℝ] E)
    (B : Expansion X E T) : Prop where
  table : Expands (Z ∘ a) B.Y
  force : Expands (f ∘ a) B.f
  response : Expands (W ∘ a) B.W
  feedback : Expands (D ∘ a) B.D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
