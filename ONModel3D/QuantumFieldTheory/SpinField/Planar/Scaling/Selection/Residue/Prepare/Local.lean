module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Resolution.Center

/-! Analytic monomial germs. Both the monomial and its analytic
unit are kept when a further substitution is made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Finsupp
open scoped Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {f g : (ι → ℝ) → ℝ}

def Prepared (f : (ι → ℝ) → ℝ) : Prop :=
  ∃ (α : ι →₀ ℕ) (u : (ι → ℝ) → ℝ), AnalyticAt ℝ u 0 ∧ u 0 ≠ 0 ∧
    f =ᶠ[𝓝 0] fun y => mono α y * u y

theorem coord (i : ι) : AnalyticAt ℝ (fun y : ι → ℝ => y i) 0 :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt _

theorem mono_analytic (α : ι →₀ ℕ) : AnalyticAt ℝ (mono α) 0 := by
  have he : mono α = ∏ i : ι, (fun y : ι → ℝ => y i) ^ α i := by
    ext y
    simp [mono,Finset.prod_apply]
  rw [he]
  exact Finset.analyticAt_prod _ fun i _ => (coord i).pow _

theorem mono_single [DecidableEq ι] (i : ι) (y : ι → ℝ) :
    mono (single i 1) y = y i := by
  simp [mono,single_apply]

theorem Prepared.congr (h : Prepared f) (he : g =ᶠ[𝓝 0] f) : Prepared g := by
  obtain ⟨a,u,hu,hn,hf⟩ := h
  exact ⟨a,u,hu,hn,he.trans hf⟩

theorem Prepared.unit (ha : AnalyticAt ℝ f 0) (hn : f 0 ≠ 0) : Prepared f :=
  ⟨0,f,ha,hn,Eventually.of_forall (fun y => by simp [mono])⟩

theorem Prepared.mono (α : ι →₀ ℕ) : Prepared (Residue.mono α) :=
  ⟨α,fun _ => 1,analyticAt_const,one_ne_zero,Eventually.of_forall fun _ => (mul_one _).symm⟩

theorem Prepared.coord (i : ι) : Prepared (fun y : ι → ℝ => y i) := by
  classical
  exact (Prepared.mono (single i 1)).congr (Eventually.of_forall fun y => (mono_single i y).symm)

theorem Prepared.mul (hf : Prepared f) (hg : Prepared g) :
    Prepared (fun y => f y * g y) := by
  obtain ⟨a,u,hu,hn,hf⟩ := hf
  obtain ⟨b,v,hv,hm,hg⟩ := hg
  refine ⟨a+b,_,hu.mul hv,mul_ne_zero hn hm,?_⟩
  filter_upwards [hf,hg] with y h₁ h₂
  rw [h₁,h₂,mono_add,mul_mul_mul_comm,Pi.mul_apply]

theorem Prepared.pow (hf : Prepared f) (n : ℕ) : Prepared (fun y => (f y)^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact Prepared.unit analyticAt_const one_ne_zero
  | succ n ih => simp only [pow_succ]; exact ih.mul hf

omit [Fintype κ] in
theorem Prepared.product (s : Finset κ) (f : κ → (ι → ℝ) → ℝ)
    (hf : ∀ i, Prepared (f i)) : Prepared (fun y => ∏ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Prepared.unit analyticAt_const one_ne_zero
  | @insert i s hi ih => simp only [Finset.prod_insert hi]; exact (hf i).mul ih

theorem Prepared.subst (hf : Prepared f) {π : (κ → ℝ) → (ι → ℝ)}
    (ha : AnalyticAt ℝ π 0) (h₀ : π 0 = 0) (hp : ∀ i, Prepared (fun x => π x i)) :
    Prepared (f ∘ π) := by
  obtain ⟨a,u,hu,hn,he⟩ := hf
  have h : Prepared (Residue.mono a ∘ π) :=
    Prepared.product _ (fun i x => π x i ^ a i) fun i => (hp i).pow _
  have ht : Prepared (u ∘ π) :=
    Prepared.unit (hu.comp_of_eq ha h₀) (by rwa [Function.comp_apply,h₀])
  have hπ := ha.continuousAt.tendsto
  rw [h₀] at hπ
  exact (h.mul ht).congr (he.comp_tendsto hπ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
