module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Action

/-! The measured Euler equation for the entries of a table implies
the chain rule for every analytic scalar reading. A test need only
separate the entries of the real Banach space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open Measured MvPowerSeries IsLocalRing Filter
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_tail)
open Separated (speed)
open Network.Flow (analytic_apply)
open scoped Topology

variable {ι X Ω : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : ι → MvPowerSeries ι ℝ} {M n : ℕ}
    {u : (ι → ℝ) → X} {f : X → ℝ} {Y : ι → (ι → ℝ) → X}

def specialize (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    MvPowerSeries ι ℝ →ₐ[ℝ] Jet ℂ n :=
  ((realForm n).val.comp ψ).comp (read F M)

omit [Fintype ι] [DecidableEq ι] in
theorem specialize_tail (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker (specialize ψ).toRingHom := by
  intro p hp
  have he : read F M p = 0 := read_tail F M hp
  change ((realForm n).val.comp ψ) (read F M p) = 0
  rw [he,map_zero]

def tangent (u : (ι → ℝ) → X) (i : ι) (x : ι → ℝ) : X :=
  fderiv ℝ u x (Pi.single i 1)

theorem tangent_analytic (hu : AnalyticAt ℝ u 0) (i : ι) :
    AnalyticAt ℝ (tangent u i) 0 :=
  analytic_apply hu.fderiv analyticAt_const

theorem chain (hu : AnalyticAt ℝ u 0) (hf : AnalyticAt ℝ f (u 0))
    (hz : ∀ i, constantCoeff (F i) = 0)
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    euler n (specialize ψ (formal (f ∘ u))) =
      ∑ i, specialize ψ (formal (fun x => fderiv ℝ f (u x) (tangent u i x))) * speed ψ i := by
  refine (Cotangent.chain ψ hz hn (formal (f ∘ u))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := analytic_apply (hf.fderiv.comp hu) (tangent_analytic hu i)
  rw [derivative (hf.comp hu) h i]
  · rfl
  filter_upwards [hu.eventually_analyticAt,hu.continuousAt.eventually hf.eventually_analyticAt]
    with x hx hfx
  rw [fderiv_comp _ hfx.differentiableAt hx.differentiableAt]
  rfl

private theorem difference_sum (hu : AnalyticAt ℝ u 0)
    (hY : ∀ i, AnalyticAt ℝ (Y i) 0)
    {L : (ι → ℝ) → X →L[ℝ] ℝ} (hL : AnalyticAt ℝ L 0)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) :
    (∑ i, specialize ψ (formal (fun x => L x (tangent u i x - Y i x))) * speed ψ i) =
      (∑ i, specialize ψ (formal (fun x => L x (tangent u i x))) * speed ψ i) -
      ∑ i, specialize ψ (formal (fun x => L x (Y i x))) * speed ψ i := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_sub]
  rw [formal_sub (analytic_apply hL (tangent_analytic hu i)) (analytic_apply hL (hY i)),
    map_sub,sub_mul]

theorem chain_of_entries {C : Ω → X →L[ℝ] ℝ}
    (hC : ∀ x, (∀ c, C c x = 0) → x = 0)
    (hu : AnalyticAt ℝ u 0) (hY : ∀ i, AnalyticAt ℝ (Y i) 0)
    (hf : AnalyticAt ℝ f (u 0)) (hz : ∀ i, constantCoeff (F i) = 0)
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (he : ∀ c, euler n (specialize ψ (formal (C c ∘ u))) =
      ∑ i, specialize ψ (formal (C c ∘ Y i)) * speed ψ i) :
    euler n (specialize ψ (formal (f ∘ u))) =
      ∑ i, specialize ψ (formal (fun x => fderiv ℝ f (u x) (Y i x))) * speed ψ i := by
  let g := fun i x => tangent u i x - Y i x
  have hg (i) : AnalyticAt ℝ (g i) 0 := (tangent_analytic hu i).sub (hY i)
  have h (c) : ∑ i, specialize ψ (formal (C c ∘ g i)) * speed ψ i = 0 := by
    refine (difference_sum hu hY (L := fun _ => C c) analyticAt_const ψ).trans ?_
    have hc := chain hu ((C c).analyticAt _) hz hn ψ
    simp only [(C c).fderiv] at hc
    exact sub_eq_zero.mpr (hc.symm.trans (he c))
  rw [chain hu hf hz hn ψ,← sub_eq_zero]
  exact (difference_sum hu hY (hf.fderiv.comp hu) ψ).symm.trans
    (moving hC (specialize_tail ψ) hg h (hf.fderiv.comp hu))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
