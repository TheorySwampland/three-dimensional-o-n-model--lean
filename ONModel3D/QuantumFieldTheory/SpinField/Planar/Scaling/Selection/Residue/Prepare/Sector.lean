module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Cancel
import Mathlib.Tactic.Ring

/-! Compare the last variable with a monomial along the visit.
In the outer region stop at the first coordinate where the
successive residual quotient no longer tends to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter Finsupp
open scoped Topology

variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} {t : ℕ → ℝ} {a : ι →₀ ℕ}

structure Crossing (a : ι →₀ ℕ) (x : ℕ → ι → ℝ) (t : ℕ → ℝ) where
  i : ι
  b : ι →₀ ℕ
  d : ι →₀ ℕ
  factors : a = b + single i 1 + d
  e : ℕ → ℝ
  r : ℕ → ℝ
  c : ℝ
  small : Tendsto e atTop (𝓝 0)
  limit : Tendsto r atTop (𝓝 c)
  last : ∀ᶠ n in atTop, t n = mono b (x n) * e n
  part : ∀ᶠ n in atTop, x n i = e n * r n

def Inner (a : ι →₀ ℕ) (x : ℕ → ι → ℝ) (t : ℕ → ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (c : ℝ), Tendsto r atTop (𝓝 c) ∧ ∀ᶠ n in atTop, t n = mono a (x n) * r n

theorem crossing (x : ℕ → ι → ℝ) (ht : Tendsto t atTop (𝓝 0)) (a : ι →₀ ℕ) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      ((∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, t (σ n) = mono a (x (σ n)) * e n) ∨
        Nonempty (Crossing a (x ∘ σ) (t ∘ σ))) := by
  classical
  induction a using mono_induction with
  | zero =>
    exact ⟨id,tendsto_id,Or.inl ⟨t,ht,Eventually.of_forall fun n => by simp [mono]⟩⟩
  | step a i ih =>
    obtain ⟨σ,hσ,h⟩ := ih
    rcases h with ⟨e,he,hv⟩|⟨⟨u⟩⟩
    · rcases ratio (fun n => x (σ n) i) e with ⟨v,hv',hh⟩|⟨τ,v,c,hτ,hv',hh⟩
      · refine ⟨σ,hσ,Or.inl ⟨v,hv',?_⟩⟩
        filter_upwards [hv,hh] with n hn hn'
        rw [hn,hn',mono_add,mono_single,mul_assoc]
      exact ⟨σ ∘ τ,hσ.comp hτ,Or.inr ⟨⟨i,a,0,(add_zero _).symm,e ∘ τ,v,c,
        he.comp hτ,hv',hτ.eventually hv,hh⟩⟩⟩
    refine ⟨σ,hσ,Or.inr ⟨⟨u.i,u.b,u.d + single i 1,?_,u.e,u.r,u.c,
      u.small,u.limit,u.last,u.part⟩⟩⟩
    exact (congrArg (· + single i 1) u.factors).trans (add_assoc _ _ _)

theorem Crossing.identity (u : Crossing a x t) :
    ∀ᶠ n in atTop, mono a (x n) = t n * (u.r n * mono u.d (x n)) := by
  classical
  filter_upwards [u.last,u.part] with n h₁ h₂
  rw [congrArg (fun b => mono b (x n)) u.factors,mono_add,mono_add,mono_single,h₁,h₂]
  ring

theorem sector (hx : Tendsto x atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0)) (a : ι →₀ ℕ) :
    ∃ σ : ℕ → ℕ, Tendsto σ atTop atTop ∧
      (Inner a (x ∘ σ) (t ∘ σ) ∨ ∃ u : Crossing a (x ∘ σ) (t ∘ σ), u.c * mono u.d 0 = 0) := by
  obtain ⟨σ,hσ,h⟩ := crossing x ht a
  refine ⟨σ,hσ,?_⟩
  rcases h with ⟨e,he,hv⟩|⟨⟨u⟩⟩
  · exact Or.inl ⟨e,0,he,hv⟩
  by_cases hc : u.c * mono u.d 0 = 0
  · exact Or.inr ⟨u,hc⟩
  have hm := u.limit.mul ((mono_analytic u.d).continuousAt.tendsto.comp (hx.comp hσ))
  refine Or.inl ⟨_,_,hm.inv₀ hc,?_⟩
  filter_upwards [u.identity,hm.eventually_ne hc] with n hn hn'
  rw [hn]
  exact (mul_inv_cancel_right₀ hn' _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
