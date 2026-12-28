module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Order

/-! The physical input on finite stationary arcs can be stated before
choosing a principalization. On the chart the order, the derivative
coefficients and both contractions then follow from analytic identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter
open scoped Topology

variable {U X E T σ : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {l : Filter σ} {P : T →L[ℝ] E} {J : X →L[ℝ] E}

section

variable {Z : U → T} {f : U → X} {W : U → E →L[ℝ] T} {D : U → E →L[ℝ] E}

theorem exists_onArc (hz : AnalyticAt ℝ Z 0) (hf : AnalyticAt ℝ f 0)
    (hw : AnalyticAt ℝ W 0) (hd : AnalyticAt ℝ D 0)
    {a : ℝ → U} (ha : AnalyticAt ℝ a 0) (ha₀ : a 0 = 0) :
    ∃ B, OnArc a Z f W D B := by
  obtain ⟨z, h₁⟩ := expands_of_analytic (hz.comp_of_eq ha ha₀)
  obtain ⟨u, h₂⟩ := expands_of_analytic (hf.comp_of_eq ha ha₀)
  obtain ⟨w, h₃⟩ := expands_of_analytic (hw.comp_of_eq ha ha₀)
  obtain ⟨d, h₄⟩ := expands_of_analytic (hd.comp_of_eq ha ha₀)
  exact ⟨⟨z,u,w,d⟩, h₁, h₂, h₃, h₄⟩

/-- For each analytic arc of finite drift order, test the actual
differentiated constraints and the finite table limit. -/
def ArcTest (l : Filter σ) (P : T →L[ℝ] E) (J : X →L[ℝ] E)
    (Z : U → T) (f : U → X) (W : U → E →L[ℝ] T) (D : U → E →L[ℝ] E) : Prop :=
  ∀ a : ℝ → U, AnalyticAt ℝ a 0 → a 0 = 0 → ∀ B, OnArc a Z f W D B →
    ∀ m, (∀ k < m, B.f k = 0) → B.f m ≠ 0 → ∃ A, Contact l m P J A B

theorem ArcTest.pullback {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : ArcTest l P J Z f W D) {π : V → U} (hπ : AnalyticAt ℝ π 0) (h₀ : π 0 = 0) :
    ArcTest l P J (Z ∘ π) (f ∘ π) (W ∘ π) (D ∘ π) := by
  intro a ha ha₀ B hB
  exact h (π ∘ a) (hπ.comp_of_eq ha ha₀) ((congrArg π ha₀).trans h₀) B
    ⟨hB.table, hB.force, hB.response, hB.feedback⟩

end

variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace E] [CompleteSpace T]
    {α : ι →₀ ℕ} {h : (ι → ℝ) → H} {r K L : ℝ}
    {φ : (ι → ℝ) → E} {Z : (ι → ℝ) → T} {f : (ι → ℝ) → X}
    {W : (ι → ℝ) → E →L[ℝ] T} {D : (ι → ℝ) → E →L[ℝ] E}
    {Y : ι → (ι →₀ ℕ) → T} {g : ι → (ι →₀ ℕ) → E}

/-- The analytic reference equations are read from the ordinary series.
The upper comparison gives vanishing below the required order. The
reverse comparison ensures this order is attained. -/
theorem ArcTest.reads (ht : ArcTest l P J Z f W D)
    (hz : AnalyticAt ℝ Z 0) (hf : AnalyticAt ℝ f 0)
    (hw : AnalyticAt ℝ W 0) (hd : AnalyticAt ℝ D 0)
    (hp : φ =ᶠ[𝓝 0] fun z => P (Z z - Z 0))
    (hh : Principal h α r K) (hL : 0 ≤ L)
    (hl : ∀ᶠ y in 𝓝 0, ‖h y‖ ≤ L * ‖f y‖ ∧ ‖f y‖ ≤ L * ‖h y‖)
    (hY : Convergent (form φ Z W) Y r) (hg : Convergent (form φ (J ∘ f) D) g r) :
    Reads l P J α Y g := by
  intro w hw' v hv
  have ha := powerArc_analytic w v 0
  have ha₀ := powerArc_zero hw' v
  obtain ⟨B, hB⟩ := exists_onArc hz hf hw hd ha ha₀
  have hfa := hf.comp_of_eq ha ha₀
  have hzero := hB.force.zero_below hfa (hh.force_order hw' v hL (hl.mono fun _ h => h.2))
  have hlead := hB.force.leading hfa hzero (hh.force_leading hw' hv (hl.mono fun _ h => h.1))
  obtain ⟨A, hA⟩ := ht _ ha ha₀ B hB _ hzero hlead
  refine ⟨A, B, hA, fun k _ => ?_, fun k _ => ?_⟩
  · rw [hY.form_coeff hw' v hz hz hp hB.table hB.table hB.response]
    rfl
  have hb := (J.analyticAt (f 0)).comp hf
  rw [hg.form_coeff hw' v hz hb hp hB.table (hB.force.map J) hB.feedback]
  simp only [Expansion.driftError, Expansion.velocity, euler, Function.comp_apply, map_nsmul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
