module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Ramify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Factor

/-! Prepare a finite family with distinct required powers.
One solution for its scalar profile times the inherited divisor
suffices. Signed ramification does not disturb that divisor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter
open scoped Topology

variable {X ι κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι] [Fintype κ]
    {f : κ → X → ℝ} {D : X → ℝ} {x : ℕ → X} {y : ℕ → ι → ℝ}
    {π : (ι → ℝ) → X} {σ : ℕ → ℕ} {m : ℕ} {w d : κ → ℕ}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem ramified (e : ι → Bool)
    (h₀ : ramify m e 0 = 0)
    (ha : AnalyticAt ℝ (ramify m e) 0)
    (hp : Prepared (profile w f ∘ π)) :
    ∃ (a : ι →₀ ℕ) (u : (ι → ℝ) → ℝ), AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, profile w f (π (ramify m e z)) = (mono a z ^ m)^2 * u z := by
  obtain ⟨a,u,hu,hn,he⟩ := hp
  have hx : u (ramify m e 0) ≠ 0 := by rwa [h₀]
  refine ⟨a,fun z => mono a (sign e) * u (ramify m e z),
    analyticAt_const.mul (hu.comp_of_eq ha h₀),mul_ne_zero (mono_ne _ (sign_ne _)) hx,?_⟩
  have ht := ha.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [ht.eventually he] with z hz
  rw [Function.comp_apply,ramify_mono,mul_assoc] at hz
  exact hz

theorem weighted (hf : ∀ i, AnalyticAt ℝ (f i) 0) (hD : AnalyticAt ℝ D 0)
    (hm : m ≠ 0) (hw : ∀ i, w i ≠ 0) (hd : ∀ i, d i * w i = m)
    (h : Solved (fun z => D z * profile w f z) x) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ℕ → ι → ℝ) (π : (ι → ℝ) → X) (σ : ℕ → ℕ)
      (a : ι →₀ ℕ) (g : κ → (ι → ℝ) → ℝ),
      Fintype.card ι = Module.finrank ℝ X ∧ Pull x y π σ ∧ Prepared (D ∘ π) ∧ (∀ i, AnalyticAt ℝ (g i) 0) ∧
      (∃ i, g i 0 ≠ 0) ∧ ∀ᶠ z in 𝓝 0, ∀ i, f i (π z) = mono a z ^ d i * g i z := by
  obtain ⟨ι,_,y,π,σ,hdim,hπ,hp⟩ := h
  obtain ⟨h₁,h₂⟩ := split (hD.comp_of_eq hπ.analytic hπ.zero)
    ((profile_analytic w hf).comp_of_eq hπ.analytic hπ.zero) hp
  obtain ⟨e,v,τ,hτ⟩ := ramify_pull hπ.near hm
  have hk := hπ.comp hτ
  obtain ⟨a,u,hu,hn,he⟩ := ramified e hτ.zero hτ.analytic h₂
  obtain ⟨g,hg,hg',he'⟩ := extract hw hd a (fun i => (hf i).comp_of_eq hk.analytic hk.zero) hu hn he
  exact ⟨ι,inferInstance,v,_,_,a,g,hdim,hk,h₁.subst hτ.analytic hτ.zero (ramify_prepared _ _),
    hg,hg',he'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
