module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Gibbs
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Lower
import UniqueCFT.Conformal.Modular.Tomita

/-! Relative entropy of a limit of perturbed vectors. The perturbations
need not stay bounded. It suffices that the vectors converge, that the
expectations of the perturbations converge along the sequence and in the
limit vector to one number, and that they are bounded in the old vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Filter MeasureTheory Set
open Relative
open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω ξ : E} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {V A W : ℕ → ℂ → E →L[ℂ] E} {d C : ℝ}

/-- A vector fixed by the modular conjugation is cyclic when it is separating. -/
theorem cyclic_of_mirror (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hJ : (modularConjugation (standard h h')).act ξ = ξ) (hs : Cyclic M.commutant ξ) :
    Cyclic M ξ := by
  let J := modularConjugation (standard h h')
  have hd := (J.act.surjective.denseRange).comp hs J.act.continuous
  refine fun x => closure_mono ?_ (hd x)
  rintro _ ⟨Y,rfl⟩
  have hm : J.push Y.val ∈ M := by
    have hY : Y.val ∈ J.image M := by
      rw [conjugation_image h h']
      exact Y.property
    exact hY
  refine ⟨⟨_,hm⟩,?_⟩
  change J.act (Y.val (J.act ξ)) = J.act (Y.val ξ)
  rw [hJ]

theorem relative_of_limit (T : ∀ n, Perturb.Twist h h' (V n) (A n) (W n)) (hΩ : ‖Ω‖ = 1)
    (hn : ∀ n, ‖A n (Real.pi * I) Ω‖ = 1)
    (hξ : Tendsto (fun n => A n (Real.pi * I) Ω) atTop (𝓝 ξ))
    (h₁ : Tendsto (fun n => -(2 * Real.pi *
      (⟪A n (Real.pi * I) Ω, V n 0 (A n (Real.pi * I) Ω)⟫_ℂ).re)) atTop (𝓝 d))
    (h₂ : Tendsto (fun n => -(2 * Real.pi * (⟪ξ, V n 0 ξ⟫_ℂ).re)) atTop (𝓝 d))
    (h₃ : ∀ n, 2 * Real.pi * (⟪Ω, V n 0 Ω⟫_ℂ).re ≤ C) :
    IntegrableOn (integrand (score M (expect ξ) (expect Ω))) (Ioi 0) ∧
      relative M (expect ξ) (expect Ω) = d := by
  have hξ₁ : ‖ξ‖ = 1 := tendsto_nhds_unique hξ.norm (tendsto_const_nhds.congr fun n => (hn n).symm)
  have hup (ε : ℝ) (hε : 0 < ε) := lower (M := M) (C := d+ε) hξ tendsto_const_nhds hn (fun _ => hΩ)
    hξ₁ hΩ (fun n => ((T n).relative_first (hn n)).1) (by
      filter_upwards [h₁.eventually_lt_const (lt_add_of_pos_right d hε)] with n hd
      rw [((T n).relative_first (hn n)).2]
      exact hd.le)
  have hi := (hup 1 one_pos).1
  have hs := (lower (M := M) (C := C) tendsto_const_nhds hξ (fun _ => hΩ) hn hΩ hξ₁
    (fun n => ((T n).relative_last hΩ).1) (.of_forall fun n => by
      rw [((T n).relative_last hΩ).2]
      exact h₃ n)).1
  have hsep := separating_of_finite h' hs
  have hJ : (modularConjugation (standard h h')).act ξ = ξ :=
    tendsto_nhds_unique (((modularConjugation (standard h h')).act.continuous.tendsto ξ).comp hξ)
      (hξ.congr fun n => ((T n).conjugate_fixed).symm)
  have r : Regular M Ω ξ := ⟨h,h',cyclic_of_mirror h h' hJ hsep,hsep⟩
  refine ⟨hi,le_antisymm (le_of_forall_pos_le_add fun ε hε => (hup ε hε).2) ?_⟩
  exact le_of_tendsto' h₂ fun n => (T n).gibbs (hn n) r hξ₁ hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
