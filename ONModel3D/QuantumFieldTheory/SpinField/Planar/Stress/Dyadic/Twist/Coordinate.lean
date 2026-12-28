module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Jensen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The angular coordinate

The angle partition function is even and periodic. Descent to
`1 - cos θ` is holomorphic off the parallel and antipodal points
by the inverse function theorem, and at both points by removability.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open Filter Function MeromorphicOn Metric Real Set
open scoped ComplexConjugate Topology

variable {f L : ℂ → ℂ}

theorem surjective_defect : Surjective (fun z : ℂ => 1 - Complex.cos z) := by
  intro x
  obtain ⟨z, he⟩ := Complex.cos_surjective (1 - x)
  exact ⟨z, by simp [he]⟩

private theorem regular_defect (hd : Differentiable ℂ L)
    (he : ∀ z, f (1 - Complex.cos z) = L z) {x : ℂ} (hx : x ≠ 0) (hx' : x ≠ 2) :
    DifferentiableAt ℂ f x := by
  obtain ⟨z, rfl⟩ := surjective_defect x
  dsimp only at hx hx'
  have hs : Complex.sin z ≠ 0 := by
    intro hs
    have hm := Complex.sin_sq_add_cos_sq z
    rw [hs, zero_pow (by decide : 2 ≠ 0), zero_add] at hm
    rcases sq_eq_one_iff.mp hm with h | h
    · exact hx (sub_eq_zero.mpr h.symm)
    · exact hx' (by rw [h]; ring)
  let p (u : ℂ) := 1 - Complex.cos u
  have hp : HasStrictDerivAt p (Complex.sin z) z := by
    simpa only [neg_neg] using (Complex.hasStrictDerivAt_cos z).const_sub 1
  let g := hp.localInverse p _ _ hs
  have hg : DifferentiableAt ℂ g (p z) := (hp.to_localInverse hs).hasDerivAt.differentiableAt
  apply ((hd _).comp (p z) hg).congr_of_eventuallyEq
  filter_upwards [hp.eventually_right_inverse hs] with w hw
  exact (congrArg f hw.symm).trans (he _)

theorem exists_defect (hd : Differentiable ℂ L) (he : ∀ z, L (-z) = L z)
    (hp : ∀ z, ∀ k : ℤ, L (z + k * (2 * (π : ℂ))) = L z) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Set.univ ∧ ∀ z, f (1 - Complex.cos z) = L z := by
  let p (u : ℂ) := 1 - Complex.cos u
  have hsurj : Surjective p := surjective_defect
  let f := L ∘ invFun p
  have hf (z : ℂ) : f (1 - Complex.cos z) = L z := by
    let w := invFun p (p z)
    change L w = L z
    have hw : 1 - Complex.cos w = 1 - Complex.cos z := invFun_eq (hsurj (p z))
    obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.mp (show Complex.cos w = Complex.cos z from sub_right_injective hw)
    · rw [hk, show 2 * (k : ℂ) * π + w = w + k * (2 * (π : ℂ)) by ring, hp]
    · rw [hk, show 2 * (k : ℂ) * π - w = -w + k * (2 * (π : ℂ)) by ring, hp, he]
  have ha : AnalyticOnNhd ℂ p Set.univ := by
    intro z _
    unfold p
    fun_prop
  have ho : IsOpenMap p := by
    apply ha.is_constant_or_isOpenMap.resolve_left
    rintro ⟨a, h⟩
    obtain ⟨w, hw⟩ := hsurj (a + 1)
    exact one_ne_zero (add_eq_left.mp (hw.symm.trans (h w)))
  have hc : Continuous f := by
    apply (ho.isQuotientMap ha.continuous hsurj).continuous_iff.mpr
    rw [show f ∘ p = L from funext hf]
    exact hd.continuous
  refine ⟨f, ?_, hf⟩
  intro z _
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ (hc.continuousAt)
  have hn (w : ℂ) : ∀ᶠ x in 𝓝[≠] z, x ≠ w := by
    by_cases h : z = w
    · subst w
      exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds
  filter_upwards [hn 0, hn 2] with x hx hx'
  exact regular_defect hd hf hx hx'

theorem located_of_strip (he : ∀ z, f (1 - Complex.cos z) = L z)
    (hn : ∀ z : ℂ, |z.re| < π → L z ≠ 0) : Located f := by
  intro x hx
  obtain ⟨z, rfl⟩ := surjective_defect x
  obtain ⟨k, hk, _⟩ := existsUnique_sub_zsmul_mem_Ioc (show 0 < 2 * π by positivity) z.re (-π)
  let w := z - (k : ℂ) * (2 * (π : ℂ))
  have hw : Complex.cos w = Complex.cos z := Complex.cos_sub_int_mul_two_pi z k
  have hr : w.re ∈ Set.Ioc (-π) (-π + 2 * π) := by
    simpa [w, zsmul_eq_mul] using hk
  have h0 : L w = 0 := by rw [← he, hw]; exact hx
  have hπ : w.re = π := by
    refine le_antisymm (by linarith only [hr.2]) (le_of_not_gt fun h => ?_)
    exact hn w (abs_lt.mpr ⟨hr.1, h⟩) h0
  refine ⟨1 + Real.cosh w.im, by linarith only [Real.one_le_cosh w.im], ?_⟩
  change 1 - Complex.cos z = _
  rw [← hw]
  conv_lhs => rw [← Complex.re_add_im w, hπ, Complex.cos_add_mul_I, Complex.cos_pi,
    Complex.sin_pi]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
