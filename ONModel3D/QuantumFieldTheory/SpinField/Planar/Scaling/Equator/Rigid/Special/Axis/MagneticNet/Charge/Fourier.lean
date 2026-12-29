module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Character
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge.Sum

/-! Fourier resolution of a local operator on each common eigenvector.
Both the operator and its adjoint are recovered by the same family of
finite character sums. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge

open Equator.Loop.Time.Light.Symmetry (eig)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open scoped ComplexConjugate InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Subgroup (Motion H)}

theorem ratio_prod (χ φ : Character D) : ratio (prod χ φ) φ = χ := by
  apply Subtype.ext
  funext u
  change χ.val u * φ.val u * conj (φ.val u) = χ.val u
  rw [mul_assoc,mul_comm (φ.val u),character_cancel (φ.property.1 u),mul_one]

private theorem inv_ratio (χ φ : Character D) : inv (ratio χ φ) = ratio φ χ := by
  apply Subtype.ext
  funext u
  change conj (χ.val u * conj (φ.val u)) = φ.val u * conj (χ.val u)
  rw [map_mul,starRingEnd_self_apply,mul_comm]

private theorem inv_twice (χ : Character D) : inv (inv χ) = χ := by
  apply Subtype.ext
  funext u
  exact starRingEnd_self_apply (χ.val u)

variable [CompleteSpace H]

private theorem series (hd : Dense (Submodule.span ℂ (eig D) : Set H))
    {A : H →L[ℂ] H} {E : Character D → (H →L[ℂ] H)}
    (hE : ∀ χ, Acts χ (E χ))
    (h : ∀ {ψ φ : Character D} {x y : H}, Has ψ x → Has φ y →
      ⟪x,E (ratio ψ φ) y⟫_ℂ = ⟪x,A y⟫_ℂ)
    (y : H) (hy : y ∈ eig D) : HasSum (fun χ => E χ y) (A y) := by
  obtain ⟨φ,hφ⟩ := has_eig hy
  have hv (χ : Character D) := (hE χ).apply hφ
  refine hasSum_of_orthogonal_total hd ?_ ?_ ?_
  · intro χ
    have he := h (hv χ) hφ
    rw [ratio_prod] at he
    exact he.symm
  · intro χ ψ hne
    refine inner_zero (hv χ) (hv ψ) (fun he => hne ?_)
    simpa only [ratio_prod] using congrArg (fun a => ratio a φ) he
  · intro x hx
    obtain ⟨ψ,hψ⟩ := has_eig hx
    refine ⟨ratio ψ φ,(h hψ hφ).symm,fun χ hne => inner_zero hψ (hv χ) ?_⟩
    intro he
    apply hne
    rw [he,ratio_prod]

theorem generated {Ω : H} {M N : VonNeumannAlgebra H}
    (hd : ∀ u v : D, Commute u.val v.val)
    (hcompact : ∀ x : H, IsCompact (closure (Set.range fun u : D => u.val x)))
    (hdense : Dense (Submodule.span ℂ (eig D) : Set H))
    (hΩ : ∀ u : D, u.val Ω = Ω) (hc : Cyclic M.commutant Ω)
    (hm : ∀ u : D, conjugate u.val M ≤ M)
    (h : ∀ χ : Character D, ∀ X ∈ M, Acts χ X → X ∈ N) :
    M ≤ N := by
  intro A hA
  choose E hM hE he using fun χ : Character D =>
    character_average D hd hcompact hΩ hc hm χ.val χ.property.1 χ.property.2 A hA
  have ha (χ) : Acts χ (E χ) := hE χ
  have hv {ψ φ : Character D} {x y : H} (hx : Has ψ x) (hy : Has φ y) :
      ⟪x,E (ratio ψ φ) y⟫_ℂ = ⟪x,A y⟫_ℂ :=
    he (ratio ψ φ) x y (element hx hy A)
  refine mem_of_hasSum hdense (fun χ => h χ _ (hM χ) (ha χ)) (series hdense ha hv) ?_
  let e : Character D ≃ Character D := ⟨inv,inv,inv_twice,inv_twice⟩
  have hs (χ : Character D) : Acts χ (star (E (inv χ))) := by
    have hh := (ha (inv χ)).star
    rwa [inv_twice] at hh
  intro y hy
  apply e.hasSum_iff.mp
  refine series hdense (A := star A) (E := fun χ => star (E (inv χ))) hs ?_ y hy
  intro ψ φ v w hv' hw
  rw [inv_ratio,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm,← inner_conj_symm (A v) w,hv hw hv']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Charge
