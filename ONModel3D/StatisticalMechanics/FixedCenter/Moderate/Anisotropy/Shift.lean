module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy.Attach
import Mathlib.MeasureTheory.Constructions.Pi

/-! Translations of the torus preserve the law with pendants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy

open MeasureTheory LeeYang PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+}


theorem integral_relabel {I : Type} [Fintype I] (e : I ≃ I) (G : (I → Spin N) → ℝ) :
    (∫ σ, G (fun i => σ (e i)) ∂prior I N) = ∫ σ, G σ ∂prior I N := by
  have hp := measurePreserving_piCongrLeft (fun _ : I => sphereLaw N) e.symm
  refine Eq.trans ?_ (hp.integral_comp' G)
  refine integral_congr_ae (ae_of_all _ fun z => congrArg G ?_)
  funext x
  simpa using (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Spin N)
    e.symm z (e x)).symm

theorem mean_relabel {I : Type} [Fintype I] (e : I ≃ I) {H : (I → Spin N) → ℝ}
    (h : ∀ σ, H (fun i => σ (e i)) = H σ) (G : (I → Spin N) → ℝ) :
    mean H (fun σ => G fun i => σ (e i)) = mean H G := by
  have h1 := integral_relabel e fun σ => G σ * Real.exp (H σ)
  simp only [h] at h1
  exact congrArg (· / _) h1

variable {T : Type} [Fintype T] [AddCommGroup T] (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ)

/-- All pendants have the same law. -/
theorem mean_pendant (F : Spin N → ℝ) (x : T) :
    mean (pendantAction β p a b s h) (fun σ => F (σ (.inr x))) =
      mean (pendantAction β p a b s h) fun σ => F (σ (.inr 0)) := by
  let e : Vertex T ≃ Vertex T := Equiv.sumCongr (Equiv.addLeft x) (Equiv.addLeft x)
  have hl (σ : Vertex T → Spin N) (y : T) : σ (e (.inl y)) = σ (.inl (x + y)) := rfl
  have hr (σ : Vertex T → Spin N) (y : T) : σ (e (.inr y)) = σ (.inr (x + y)) := rfl
  have he (σ : Vertex T → Spin N) :
      pendantAction β p a b s h (fun i => σ (e i)) = pendantAction β p a b s h σ := by
    have h1 : Large.action β p (fun y => σ (.inl (x + y))) =
        Large.action β p fun y => σ (.inl y) :=
      congrArg (β * ·) (torusEnergy_shift p x fun y => σ (.inl y))
    simp only [pendantAction_eq, attach, hl, hr, h1]
    exact congrArg _ (Equiv.sum_comp (Equiv.addLeft x) fun y =>
      ⟪(σ (.inl y)).val, (σ (.inr y)).val⟫_ℝ +
        (h * (σ (.inr y)).val.ofLp a + s * planar a b (σ (.inr y))))
  have h2 := mean_relabel e he fun σ => F (σ (.inr 0))
  simpa only [hr, add_zero] using h2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Anisotropy
end
