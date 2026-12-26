module

public import ONModel3D.StatisticalMechanics.Cylinder.Copy.Energy
import Mathlib.Tactic

/-! The spaces for distinct energies lie in distinct eigenspaces of the
transfer acting by postcomposition. The space for an energy set is their
algebraic sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy

open Module

variable {N d L : ℕ+} {β lead E : ℝ} {R : Action N d} {p : Option Momentum}

theorem mono {I J : Set ℝ} (h : I ⊆ J) :
    copies β lead L R p I ≤ copies β lead L R p J := by
  refine Submodule.span_le.mpr ?_
  rintro F ⟨e,he,hF⟩
  exact mem_of_copy (h he) hF

theorem decomposition (β lead : ℝ) (L : ℕ+) (R : Action N d) (p : Option Momentum)
    (I : Set ℝ) :
    copies β lead L R p I = ⨆ E : I, copies β lead L R p {E.val} := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro F ⟨e,he,hF⟩
    exact (le_iSup (fun E : I => copies β lead L R p {E.val}) ⟨e,he⟩)
      (mem_singleton.mpr hF)
  exact iSup_le fun e => mono (Set.singleton_subset_iff.mpr e.property)

theorem ne_bot_iff {I : Set ℝ} :
    copies β lead L R p I ≠ ⊥ ↔ ∃ E ∈ I, copies β lead L R p {E} ≠ ⊥ := by
  rw [decomposition β lead L R p I]
  simp only [ne_eq,iSup_eq_bot,not_forall,Subtype.exists,exists_prop]

def transfer (N d L : ℕ+) (β : ℝ) : Module.End ℂ (Carrier d →ₗ[ℂ] Wave N L) :=
  LinearMap.compRight ℂ (Vacuum.B N L β)

theorem transfer_apply (β : ℝ) (F : Carrier d →ₗ[ℂ] Wave N L) (x : Carrier d) :
    transfer N d L β F x = Vacuum.B N L β (F x) := rfl

theorem le_eigenspace (β lead : ℝ) (L : ℕ+) (R : Action N d) (p : Option Momentum) (E : ℝ) :
    copies β lead L R p {E} ≤
      Module.End.eigenspace (M := Carrier d →ₗ[ℂ] Wave N L) (transfer N d L β) ((lead * Real.exp (-E) : ℝ) : ℂ) := by
  intro F hF
  refine Module.End.mem_eigenspace_iff.mpr (LinearMap.ext fun x => ?_)
  exact Vacuum.eigen_iff.mp ((mem_singleton.mp hF).2 x).1

theorem value_injective (h : lead ≠ 0) :
    Function.Injective (fun E : ℝ => ((lead * Real.exp (-E) : ℝ) : ℂ)) := by
  intro x y he
  exact neg_injective (Real.exp_injective (mul_left_cancel₀ h (Complex.ofReal_injective he)))

theorem independent_of_eigen {M ι : Type*} [AddCommGroup M] [Module ℂ M]
    (T : Module.End ℂ M) (P : ι → Submodule ℂ M) {v : ι → ℂ} (hv : Function.Injective v)
    (hP : ∀ i, P i ≤ Module.End.eigenspace T (v i)) : iSupIndep P :=
  (T.eigenspaces_iSupIndep.comp hv).mono hP

theorem independent (β : ℝ) (h : lead ≠ 0) (L : ℕ+) (R : Action N d) (p : Option Momentum) :
    iSupIndep (fun E : ℝ => copies β lead L R p {E}) :=
  independent_of_eigen (M := Carrier d →ₗ[ℂ] Wave N L) (transfer N d L β)
    (fun E => copies β lead L R p {E}) (value_injective h) (le_eigenspace β lead L R p)

theorem linearIndependent {ι : Type*} (h : lead ≠ 0) {energy : ι → ℝ}
    (he : Function.Injective energy) {f : ι → Carrier d →ₗ[ℂ] Wave N L}
    (hf : ∀ i, IsCopy β lead R p (energy i) (f i)) (hne : ∀ i, f i ≠ 0) :
    LinearIndependent ℂ f :=
  iSupIndep.linearIndependent (R := ℂ) (N := Carrier d →ₗ[ℂ] Wave N L) (fun i => copies β lead L R p {energy i})
    ((independent β h L R p).comp he)
    (fun i => mem_singleton.mpr (hf i)) hne

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Copy
end
