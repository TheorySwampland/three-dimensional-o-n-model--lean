module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Mirror
import Mathlib.Tactic.Ring

/-! Translations and reflections of the action with pendants,
research/critical-state/work/moderate.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] {a b k : Fin N}

omit [Fintype T] in
/-- Translate the lattice spins and their pendants. -/
def shift (z : T) (σ : Vertex T → Spin N) : Vertex T → Spin N :=
  fun v => σ (Sum.map (· + z) (· + z) v)

theorem integral_shift (z : T) (F : (Vertex T → Spin N) → ℝ) :
    ∫ σ, F (shift z σ) ∂prior (Vertex T) N = ∫ σ, F σ ∂prior (Vertex T) N := by
  let e : Vertex T ≃ Vertex T := Equiv.sumCongr (Equiv.addRight z) (Equiv.addRight z)
  have hm := measurePreserving_piCongrLeft (fun _ : Vertex T => sphereLaw N) e.symm
  have he (σ : Vertex T → Spin N) :
      MeasurableEquiv.piCongrLeft (fun _ : Vertex T => Spin N) e.symm σ = shift z σ := by
    funext v
    obtain ⟨w, rfl⟩ := e.symm.surjective v
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    exact congrArg σ (e.apply_symm_apply w).symm
  have := hm.integral_comp (MeasurableEquiv.measurableEmbedding _) F
  simpa only [he] using this

variable (β : ℝ) (p : Site →+ T) (s h : ℝ)

theorem pendant_shift (a b : Fin N) (z : T) (σ : Vertex T → Spin N) :
    pendantAction β p a b s h (shift z σ) = pendantAction β p a b s h σ := by
  have h1 : exchange source (sink p) (strength β) (shift z σ) =
      exchange source (sink p) (strength β) σ := by
    rw [exchange, exchange, Fintype.sum_sum_type, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Fintype.sum_equiv ((Equiv.addRight z).prodCongr (Equiv.refl _)) _ _ fun e => ?_
      have : e.1 + p (Pi.single e.2 1) + z = e.1 + z + p (Pi.single e.2 1) := add_right_comm _ _ _
      simp only [shift, source, sink, strength, Sum.elim_inl, Sum.map_inl, Large.target, this]
      rfl
    · exact Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => rfl
  have h2 (F : Spin N → ℝ) : ∑ x, F (shift z σ (.inr x)) = ∑ x, F (σ (.inr x)) :=
    Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => rfl
  rw [pendantAction, h1, h2 fun s => s.val a, h2 (planar a b), pendantAction]

theorem mean_shift (a b : Fin N) (z : T) (F : (Vertex T → Spin N) → ℝ) :
    mean (pendantAction β p a b s h) (fun σ => F (shift z σ)) =
      mean (pendantAction β p a b s h) F := by
  refine congrArg (· / partition _) ?_
  rw [← integral_shift z fun σ => F σ * Real.exp (pendantAction β p a b s h σ)]
  simp only [pendant_shift]

theorem mean_pendant_site (a b : Fin N) (x : T) (F : Spin N → ℝ) :
    mean (pendantAction β p a b s h) (fun σ => F (σ (.inr x))) =
      mean (pendantAction β p a b s h) fun σ => F (σ (.inr 0)) := by
  simpa only [shift, Sum.map_inr, zero_add] using
    mean_shift β p s h a b x fun σ => F (σ (.inr 0))

theorem mean_lattice_site (a b : Fin N) (x : T) (F : Spin N → ℝ) :
    mean (pendantAction β p a b s h) (fun σ => F (σ (.inl x))) =
      mean (pendantAction β p a b s h) fun σ => F (σ (.inl 0)) := by
  simpa only [shift, Sum.map_inl, zero_add] using
    mean_shift β p s h a b x fun σ => F (σ (.inl 0))

variable {β s h}

/-- The action does not see the sign of any coordinate except the field axis. -/
theorem pendant_mirror (b : Fin N) (hk : k ≠ a) (σ : Vertex T → Spin N) :
    pendantAction β p a b s h (mirror k σ) = pendantAction β p a b s h σ := by
  simp only [pendantAction, exchange_mirror, planar, mirror_sq, mirror_other σ _ hk.symm]

theorem mean_pendant_zero (b : Fin N) (hk : k ≠ a) (v : Vertex T) :
    mean (pendantAction β p a b s h) (fun σ => (σ v).val k) = 0 :=
  mean_reflected (pendant_mirror p b hk) v

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
