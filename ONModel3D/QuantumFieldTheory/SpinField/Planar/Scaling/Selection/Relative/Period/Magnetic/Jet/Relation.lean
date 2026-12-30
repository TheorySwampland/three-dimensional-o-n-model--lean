module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Motion

/-! The columns supplied by the raw insertion are weighted by the
moving physical tangent. The chain rule transports the weights to
the detector without requiring a change of basis in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open MvPowerSeries Module IsLocalRing
open UniqueCFT.Rigidity.Approx (taylor_read letter)
open Filter
open scoped Topology

variable {ι X A R : Type} [Fintype ι] [DecidableEq ι] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [CommRing R] [Algebra ℝ R] {N : ℕ} {φ : MvPowerSeries ι ℝ →ₐ[ℝ] R}
    {g : A → (ι → ℝ) → X} {v : A → R}
    {Ω B : Type} [Fintype B] {C : Ω → X →L[ℝ] ℝ}
    {p : B → (ι → ℝ) → X} {w : B → R}
    {L : (ι → ℝ) → X →L[ℝ] ℝ}

theorem moving_eq (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)
    (hg : ∀ a, AnalyticAt ℝ (g a) 0) (hp : ∀ b, AnalyticAt ℝ (p b) 0)
    (h : ∀ c, ∑ a, φ (formal (C c ∘ g a)) * v a =
      ∑ b, φ (formal (C c ∘ p b)) * w b) (hL : AnalyticAt ℝ L 0) :
    ∑ a, φ (formal (fun x => L x (g a x))) * v a =
      ∑ b, φ (formal (fun x => L x (p b x))) * w b := by
  let u := Sum.elim g p
  let t := Sum.elim v (fun b => -w b)
  have hu : ∀ i, AnalyticAt ℝ (u i) 0 := by
    rintro (a|b)
    · exact hg a
    exact hp b
  have ht (c) : ∑ i, φ (formal (C c ∘ u i)) * t i = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [u,t,Sum.elim_inl,Sum.elim_inr,mul_neg,Finset.sum_neg_distrib,h,add_neg_cancel]
  have he := moving hC hφ hu ht hL
  rw [Fintype.sum_sum_type] at he
  simpa only [u,t,Sum.elim_inl,Sum.elim_inr,mul_neg,Finset.sum_neg_distrib,← sub_eq_add_neg,
    sub_eq_zero] using he

open Measured
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Separated (speed)

variable {F : ι → MvPowerSeries ι ℝ} {M n : ℕ} {u : (ι → ℝ) → X} {f : X → ℝ}
    {r : A → Jet ℂ n}

theorem variation (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hu : AnalyticAt ℝ u 0) (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hf : AnalyticAt ℝ f (u 0)) (hz : ∀ i, constantCoeff (F i) = 0)
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (he : ∀ c, euler n (specialize ψ (formal (C c ∘ u))) =
      ∑ i, specialize ψ (formal (C c ∘ g i)) * r i) :
    euler n (specialize ψ (formal (f ∘ u))) =
      ∑ i, specialize ψ (formal (fun x => fderiv ℝ f (u x) (g i x))) * r i := by
  refine (chain hu hf hz hn ψ).trans (moving_eq hC (specialize_tail ψ)
    (tangent_analytic hu) hg (v := speed ψ) (w := r) ?_ (hf.fderiv.comp hu))
  intro c
  have hc := chain hu ((C c).analyticAt _) hz hn ψ
  simp only [(C c).fderiv] at hc
  exact hc.symm.trans (he c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
