module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Exponential
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SpatialMirror
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A common cutoff realizes both local forms on products of tests.
Opposite exponentials produce quadratic polynomials. Comparing their
even parts identifies the two forms and their odd parts give the
vanishing derivative for simultaneous translations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick

open QFTInfra.Foundation
open Critical (RealTest)

variable {T S : RealTest →ₗ[ℝ] RealTest →ₗ[ℝ] ℝ} {U : Set (Point 2)}

theorem tsupport_axisDerivative (i : Fin 3) (f : RealTest) :
    tsupport (⇑(axisDerivative i f)) ⊆ tsupport (⇑f) :=
  SchwartzMap.tsupport_lineDerivOp_subset (Pi.single i 1 : Point 2) f

theorem hasCompactSupport_axisDerivative (i : Fin 3) {f : RealTest}
    (hf : HasCompactSupport (⇑f)) : HasCompactSupport (⇑(axisDerivative i f)) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_axisDerivative i f)

theorem exists_contact_cutoff (hU : IsOpen U) {K : Set (Point 2)}
    (hk : IsCompact K) (hku : K ⊆ U) :
    ∃ χ : RealTest, HasCompactSupport (⇑χ) ∧ tsupport (⇑χ) ⊆ U ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨V,hV,hkv,hvu,hc⟩ := exists_open_between_and_isCompact_closure hk hU hku
  obtain ⟨χ,hs,_,hv,h₁⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hk.isClosed hkv
  have he : tsupport χ = closure V := congrArg closure hv
  have hχ : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rwa [he]
  have hχu : tsupport χ ⊆ U := by rwa [he]
  exact ⟨hχ.toSchwartzMap hs, hχ, hχu, fun x hx => (h₁ x).mp hx⟩

private theorem LocalForm.expansion (hT : LocalForm T U) (i : Fin 3) (t : ℝ)
    (f g χ : RealTest) (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hχ : HasCompactSupport (⇑χ)) (hfu : tsupport (⇑f) ⊆ U) (hχu : tsupport (⇑χ) ⊆ U)
    (he : ∀ x ∈ tsupport (⇑g), χ x = 1) :
    T (expTest i (-t) f hf) (negativeLaplace (expTest i t g hg)) =
      T f (negativeLaplace g) - 2 * t * T f (axisDerivative i g) - t^2 * T f g := by
  have hl (x) (hx : x ∈ tsupport (⇑(negativeLaplace (expTest i t g hg)))) : χ x = 1 := by
    have hh := tsupport_negativeLaplace_subset _ hx
    rw [tsupport_expTest] at hh
    exact he x hh
  rw [hT.factor _ _ χ (hasCompactSupport_expTest i (-t) f hf) hχ
      (by rwa [tsupport_expTest]) hχu hl,
    hT.factor f (negativeLaplace g) χ hf hχ hfu hχu
      (fun x hx => he x (tsupport_negativeLaplace_subset g hx)),
    hT.factor f (axisDerivative i g) χ hf hχ hfu hχu
      (fun x hx => he x (tsupport_axisDerivative i g hx)),
    hT.factor f g χ hf hχ hfu hχu he, testMul_expTest_negativeLaplace]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]

variable (hT : LocalForm T U) (hS : LocalForm S U) (hU : IsOpen U)
  (hTS : ∀ f g, T f (negativeLaplace g) = S g (negativeLaplace f))

include hT hS hU hTS

private theorem LocalForm.contact_coefficients (i : Fin 3) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hfu : tsupport (⇑f) ⊆ U) (hgu : tsupport (⇑g) ⊆ U) :
    T f g = S g f ∧ T f (axisDerivative i g) + S g (axisDerivative i f) = 0 := by
  obtain ⟨χ,hχ,hχu,h₁⟩ := exists_contact_cutoff hU (hf.isCompact.union hg.isCompact)
    (Set.union_subset hfu hgu)
  have h (t : ℝ) :
      T f (negativeLaplace g) - 2 * t * T f (axisDerivative i g) - t^2 * T f g =
      S g (negativeLaplace f) - 2 * (-t) * S g (axisDerivative i f) - (-t)^2 * S g f := by
    rw [← hT.expansion i t f g χ hf hg hχ hfu hχu (fun x hx => h₁ x (.inr hx)),
      ← hS.expansion i (-t) g f χ hg hf hχ hgu hχu (fun x hx => h₁ x (.inl hx)),
      neg_neg, hTS]
  constructor <;> linarith only [h 1, h (-1), hTS f g]

theorem LocalForm.contact_symm (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hfu : tsupport (⇑f) ⊆ U) (hgu : tsupport (⇑g) ⊆ U) :
    T f g = S g f :=
  (hT.contact_coefficients hS hU hTS 0 f g hf hg hfu hgu).1

theorem LocalForm.contact_derivative (i : Fin 3) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g))
    (hfu : tsupport (⇑f) ⊆ U) (hgu : tsupport (⇑g) ⊆ U) :
    T (axisDerivative i f) g + T f (axisDerivative i g) = 0 := by
  rw [hT.contact_symm hS hU hTS _ g (hasCompactSupport_axisDerivative i hf) hg
    ((tsupport_axisDerivative i f).trans hfu) hgu, add_comm]
  exact (hT.contact_coefficients hS hU hTS i f g hf hg hfu hgu).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick
end
