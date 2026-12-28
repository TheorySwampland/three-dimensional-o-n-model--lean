module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Local
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Local analytic substitutions tracked along a subsequence.
The degree of a final monomial may depend on the original sequence
and on the chosen refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter
open scoped Topology

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : ℕ → X} {y : ℕ → Y} {z : ℕ → Z} {π : Y → X} {ρ : Z → Y}
    {σ τ : ℕ → ℕ} {f g : X → ℝ}

structure Pull (x : ℕ → X) (y : ℕ → Y) (π : Y → X) (σ : ℕ → ℕ) : Prop where
  index : Tendsto σ atTop atTop
  near : Tendsto y atTop (𝓝 0)
  analytic : AnalyticAt ℝ π 0
  zero : π 0 = 0
  lift : ∀ᶠ n in atTop, π (y n) = x (σ n)

theorem Pull.tendsto (h : Pull x y π σ) : Tendsto π (𝓝 0) (𝓝 0) := by
  simpa only [h.zero] using h.analytic.continuousAt.tendsto

theorem Pull.id (hx : Tendsto x atTop (𝓝 0)) : Pull x x id id :=
  ⟨tendsto_id,hx,analyticAt_id,rfl,Eventually.of_forall fun _ => rfl⟩

theorem Pull.comp (h : Pull x y π σ) (k : Pull y z ρ τ) : Pull x z (π ∘ ρ) (σ ∘ τ) := by
  refine ⟨h.index.comp k.index,k.near,h.analytic.comp_of_eq k.analytic k.zero,
    by rw [Function.comp_apply,k.zero,h.zero],?_⟩
  filter_upwards [k.index.eventually h.lift,k.lift] with n h₁ h₂
  rw [Function.comp_apply,h₂,h₁]
  rfl

theorem Pull.refine (h : Pull x y π σ) (ht : Tendsto τ atTop atTop) :
    Pull x (y ∘ τ) π (σ ∘ τ) :=
  ⟨h.index.comp ht,h.near.comp ht,h.analytic,h.zero,ht.eventually h.lift⟩

theorem Pull.prod {t : ℕ → ℝ} (h : Pull x y π σ) (ht : Tendsto t atTop (𝓝 0)) :
    Pull (fun n => (x n,t n)) (fun n => (y n,t (σ n)))
      (fun a : Y × ℝ => (π a.1,a.2)) σ := by
  refine ⟨h.index,h.near.prodMk_nhds (ht.comp h.index),
    (h.analytic.comp_of_eq (f := Prod.fst) (x := (0 : Y × ℝ)) analyticAt_fst rfl).prod analyticAt_snd,
    Prod.ext h.zero rfl,?_⟩
  exact h.lift.mono fun _ he => Prod.ext he rfl

def Solved (f : X → ℝ) (x : ℕ → X) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (y : ℕ → ι → ℝ) (π : (ι → ℝ) → X) (σ : ℕ → ℕ),
    Fintype.card ι = Module.finrank ℝ X ∧ Pull x y π σ ∧ Prepared (f ∘ π)

theorem Solved.congr (h : Solved f x) (he : g =ᶠ[𝓝 0] f) : Solved g x := by
  obtain ⟨ι,_,u,a,t,hd,ht,hf⟩ := h
  exact ⟨ι,inferInstance,u,a,t,hd,ht,hf.congr (he.comp_tendsto ht.tendsto)⟩

theorem Pull.solve (h : Pull x y π σ) (hX : Module.finrank ℝ Y = Module.finrank ℝ X)
    (hf : Solved (f ∘ π) y) : Solved f x := by
  obtain ⟨ι,_,u,a,t,hd,ht,hf⟩ := hf
  exact ⟨ι,inferInstance,u,π ∘ a,σ ∘ t,hd.trans hX,h.comp ht,hf⟩

theorem Pull.finish {ι : Type} [Fintype ι] {u : ℕ → ι → ℝ} {a : (ι → ℝ) → X}
    (h : Pull x u a σ) (hd : Fintype.card ι = Module.finrank ℝ X)
    (hf : Prepared (f ∘ a)) : Solved f x :=
  ⟨ι,inferInstance,u,a,σ,hd,h,hf⟩

def Resolves (f : X → ℝ) : Prop := ∀ x : ℕ → X, Tendsto x atTop (𝓝 0) → Solved f x

theorem Pull.resolve (h : Pull x y π σ) (hX : Module.finrank ℝ Y = Module.finrank ℝ X)
    (hf : Resolves (f ∘ π)) : Solved f x :=
  h.solve hX (hf _ h.near)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
