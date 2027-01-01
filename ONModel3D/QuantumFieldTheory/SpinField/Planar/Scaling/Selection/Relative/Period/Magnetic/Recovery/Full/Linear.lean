module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Variation.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Operator

/-! Differentiate a tested nonlinear update along each independent coefficient of the varying graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset Filter
open Magnetic.Germ (specialize formal)
open Network.Flow (analytic_apply)
open scoped Topology

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {f g : (ι → ℝ) × E → E} {x : (ι → ℝ) → E} {L : (ι → ℝ) → E →L[ℝ] ℝ}
    {A B : (ι → ℝ) → E →L[ℝ] E}

def path (x : (ι → ℝ) → E) (v : E) (t : ℝ) (z : ι → ℝ) := x z + t • v

def target (L : (ι → ℝ) → E →L[ℝ] ℝ) (f : (ι → ℝ) × E → E)
    (x : (ι → ℝ) → E) (v : E) (p : (ι → ℝ) × ℝ) :=
  L p.1 (f (p.1,path x v p.2 p.1))

omit [CompleteSpace E] [DecidableEq ι] in
theorem target_analytic (hx : AnalyticAt ℝ x 0) (hf : AnalyticAt ℝ f (0,x 0))
    (hl : AnalyticAt ℝ L 0) (v : E) :
    AnalyticAt ℝ (target L f x v) (0,0) := by
  have hu : AnalyticAt ℝ (fun p : (ι → ℝ) × ℝ => path x v p.2 p.1) (0,0) :=
    (hx.comp_of_eq analyticAt_fst rfl).add (analyticAt_snd.smul analyticAt_const)
  exact analytic_apply (hl.comp_of_eq analyticAt_fst rfl)
    (hf.comp_of_eq (analyticAt_fst.prod hu) (by simp [path]))

omit [Fintype ι] [CompleteSpace E] [DecidableEq ι] in
theorem target_derivative (L : (ι → ℝ) → E →L[ℝ] ℝ)
    (hf : ∀ᶠ z in 𝓝 0, HasFDerivAt (fun w => f (z,w)) (A z) (x z)) (v : E) :
    ∀ᶠ z in 𝓝 0, HasDerivAt (fun t => target L f x v (z,t)) (L z (A z v)) 0 := by
  filter_upwards [hf] with z hz
  have ht : HasDerivAt (fun t => path x v t z) v 0 := by
    simpa only [path,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (x z))
  exact (L z).hasFDerivAt.comp_hasDerivAt 0
    (hz.comp_hasDerivAt_of_eq 0 ht (by simp [path]))

theorem linear_response (hx : AnalyticAt ℝ x 0) (hf : AnalyticAt ℝ f (0,x 0))
    (hg : AnalyticAt ℝ g (0,x 0)) (hl : AnalyticAt ℝ L 0)
    (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0)
    (h₁ : ∀ᶠ z in 𝓝 0, HasFDerivAt (fun w => f (z,w)) (A z) (x z))
    (h₂ : ∀ᶠ z in 𝓝 0, HasFDerivAt (fun w => g (z,w)) (B z) (x z))
    (D : Values n E)
    (he : ∀ j, ∀ᶠ t in 𝓝 0,
      specialize ψ (formal (fun z => L z (f (z,path x (D j) t z)))) =
      specialize ψ (formal (fun z => L z (g (z,path x (D j) t z))))) :
    pair (expand hn ψ L) (apply (expand hn ψ A) D) =
      pair (expand hn ψ L) (apply (expand hn ψ B) D) := by
  rw [probe_apply hn ψ hl ha,probe_apply hn ψ hl hb]
  refine sum_congr rfl fun j _ => congrArg (· * basis n j) ?_
  exact Variation.differentiate ψ (target_analytic hx hf hl _) (target_analytic hx hg hl _)
    (he j) (target_derivative L h₁ _) (target_derivative L h₂ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
