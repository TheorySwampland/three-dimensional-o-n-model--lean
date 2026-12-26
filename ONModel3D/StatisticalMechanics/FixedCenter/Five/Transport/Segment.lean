module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Domain
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Hessian
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-! Derivatives along an interpolated graph. Differentiating a velocity extension
only uses agreement on the support. At an interior point the projection of this
agreement set is dense, so both derivative matrices must agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open Matrix MeasureTheory Set Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ → ℝ} {s : ℝ}
  {x a d : ι → ℝ} {T g : (ι → ℝ) → ι → ℝ} {p q : (ι → ℝ) → ℝ}
  {μ ν : Measure (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

theorem hasFDerivAt_segment (h : DifferentiableAt ℝ T x) (s : ℝ) :
    HasFDerivAt (fun u => point s (u, T u)) (linear (mix (jac T x) s)) x := by
  have hd := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul (1 - s)).add
    (h.hasFDerivAt.const_smul s)
  convert! hd using 1
  ext v i
  simp [linear_apply, mix, add_mulVec, smul_mulVec, jac_mulVec]

theorem Smooth.hasFDerivAt_speed (hc : Smooth c) (h : DifferentiableAt ℝ T x) :
    HasFDerivAt (fun u => speed c (u, T u))
      (linear (diagonal (weight c (x, T x)) * (1 - jac T x))) x := by
  refine hasFDerivAt_pi'.mpr fun i => ?_
  have hv := (hasFDerivAt_apply i x).sub (hasFDerivAt_pi'.mp h.hasFDerivAt i)
  have hd := (hc.hasDerivAt_deriv _).comp_hasFDerivAt x hv
  convert! hd using 1
  ext v
  simp [linear_apply, ← mulVec_mulVec, sub_mulVec, mulVec_diagonal, jac_mulVec, weight]

theorem jac_hessian (hc : Smooth c) (hs : s ∈ Icc 0 1) (ht : DifferentiableAt ℝ T x)
    (hg : DifferentiableAt ℝ g (point s (x, T x)))
    (hpd : (diagonal (weight c (x, T x)) * jac T x).PosDef)
    (hu : UniqueDiffWithinAt ℝ {u | g (point s (u, T u)) = speed c (u, T u)} x)
    (he : g (point s (x, T x)) = speed c (x, T x)) :
    jac g (point s (x, T x)) = hessian (weight c (x, T x)) (jac T x) s := by
  apply hessian_eq_of_mul_mix (fun _ => hc.pos _) hpd hs
  have h1 := (hasFDerivAt_jac hg).comp x (hasFDerivAt_segment ht s)
  rw [← linear_mul] at h1
  have h2 := hc.hasFDerivAt_speed ht
  have e := hu.eq h1.hasFDerivWithinAt
    (h2.hasFDerivWithinAt.congr (fun _ h => h) he)
  exact (jac_eq_of_hasFDerivAt h1).symm.trans (jac_eq_of_hasFDerivAt (e ▸ h1))

theorem ExtendsSpeed.ae_jac [IsProbabilityMeasure μ] (h : ExtendsSpeed π c s g)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (hc : Smooth c) (hs : s ∈ Icc 0 1) (hπ : IsPlan μ ν π) (hr : Regular (Icc a d) c π) :
    ∀ᵐ z ∂π, DifferentiableAt ℝ g (point s z) ∧ jac g (point s z) =
      hessian (weight c z) (jac (target π) z.1) s := by
  let A := {x | g (point s (x, target π x)) = speed c (x, target π x)}
  have ha : ∀ᵐ x ∂μ, x ∈ A := by
    filter_upwards [hr.ae_target hπ (R := fun z => z ∈ π.support) Measure.support_mem_ae] with x hx
    exact h.eq _ hx
  have hcl : Icc a d ⊆ closure A := by
    rw [← hp.support]
    exact Measure.support_subset_of_isClosed isClosed_closure (ha.mono fun _ hx => subset_closure hx)
  have hd := h.ae_differentiableAt hc hπ hp.absolutelyContinuous
    (hπ.isCompact_support hp hq isCompact_Icc)
  filter_upwards [hr.ae, hπ.ae_fst hp.ae_interior, hπ.ae_fst ha, hd]
    with z hz hx hu hg
  rcases z with ⟨x, y⟩
  have he : target π x = y := hz.1
  subst y
  have h' := isOpen_interior.uniqueDiffWithinAt (𝕜 := ℝ) hx
  exact ⟨hg, jac_hessian hc hs hz.2.2.1 hg hz.2.2.2.2.2
    (h'.mono_closure (interior_subset.trans hcl)) hu⟩

omit [DecidableEq ι] in
theorem Dual.extendsSpeed {φ ψ : E → ℝ} (h : Dual (Icc a d) (cost c) π φ ψ)
    (hp : HasDensity (Icc a d) p μ) (hq : HasDensity (Icc a d) q ν)
    (hc : Smooth c) (hπ : IsPlan μ ν π)
    (hL : ∃ L, LipschitzWith L g)
    (he : ∀ x ∈ Icc a d, ∀ y ∈ Icc a d, φ x + ψ y = cost c (x, y) →
      g (point s (x, y)) = speed c (x, y)) :
    ExtendsSpeed π c s g := by
  have hb := hπ.support_subset hp hq isClosed_Icc
  exact ⟨hL, fun z hz => he _ (hb hz).1 _ (hb hz).2 (h.eq_of_mem_support hc hz)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
