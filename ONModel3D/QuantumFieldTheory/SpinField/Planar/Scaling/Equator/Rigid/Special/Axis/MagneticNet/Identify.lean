module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Algebra.Wedge.Edge
public import UniqueCFT.Analysis.Modular.Bisognano.Vector
import UniqueCFT.Conformal.Modular.Inclusion.Strip

/-! A boost word with the two physical boundary values is bounded
on the whole strip. Its real orbit and reflected value are therefore
identified by the same standard-subspace crossing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion Complex Set
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : ℂ → E} {B : ℝ → Motion E} {x : E}

private theorem bound (hadd : ∀ a b, B (a+b) = B a * B b)
    (hd : DifferentiableOn ℂ F Borchers.interior) (hc : ContinuousOn F Borchers.strip)
    (hl : ∀ t : ℝ, F t = B t x)
    (hu : ∀ t : ℝ, ‖F (t+π*I)‖ = ‖x‖) :
    ∃ C : ℝ, ∀ z ∈ Borchers.strip, ‖F z‖ ≤ C := by
  let v (s : ℝ) := (s:ℂ)*I
  have hm : MapsTo v (Icc 0 π) Borchers.strip := by
    intro s hs
    change 0 ≤ (v s).im ∧ (v s).im ≤ π
    simpa [v] using (show 0 ≤ s ∧ s ≤ π from hs)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.comp (show Continuous v from continuous_ofReal.mul continuous_const).continuousOn hm)
  refine ⟨max C ‖x‖,fun z hz => ?_⟩
  have he := re_add_im z
  rcases hz.1.eq_or_lt with h|h
  · have ht : (z.re:ℂ) = z := Complex.ext rfl h
    rw [← ht,hl,LinearIsometryEquiv.norm_map]
    exact le_max_right _ _
  rcases hz.2.eq_or_lt with k|k
  · rw [k] at he
    rw [← he,hu]
    exact le_max_right _ _
  have hi : v z.im ∈ Borchers.interior := by
    change 0 < (v z.im).im ∧ (v z.im).im < π
    simpa [v] using And.intro h k
  let T := (B z.re).toLinearIsometry.toContinuousLinearMap
  have ht : F ((z.re:ℂ) + v z.im) = T (F (v z.im)) := by
    refine strip_unique_interior
      (hd.comp ((differentiable_const (z.re:ℂ)).add differentiable_id).differentiableOn ?_)
      (hc.comp (continuous_const.add continuous_id).continuousOn ?_)
      (T.differentiable.comp_differentiableOn hd)
      (T.continuous.comp_continuousOn hc) ?_ hi
    · intro w hw
      change 0 < ((z.re:ℂ)+w).im ∧ ((z.re:ℂ)+w).im < π
      simpa using (show 0 < w.im ∧ w.im < π from hw)
    · intro w hw
      change 0 ≤ ((z.re:ℂ)+w).im ∧ ((z.re:ℂ)+w).im ≤ π
      simpa using (show 0 ≤ w.im ∧ w.im ≤ π from hw)
    · intro s
      change F ((z.re:ℂ)+s) = B z.re (F s)
      rw [← ofReal_add,hl,hl,hadd]
      rfl
  change (z.re:ℂ) + v z.im = z at he
  rw [he] at ht
  rw [ht]
  change ‖B z.re (F (v z.im))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (hC z.im hz).trans (le_max_left _ _)

theorem identify [CompleteSpace E] (L : StandardSubspace E) (C : Conjugation E)
    (h₀ : B 0 = 1) (hadd : ∀ a b, B (a+b) = B a * B b)
    (hd : DifferentiableOn ℂ F Borchers.interior) (hc : ContinuousOn F Borchers.strip)
    (hl : ∀ t : ℝ, F t = B t x) (hu : ∀ t : ℝ, F (t+π*I) = C.act (B t x))
    (h₁ : ∀ t, B t x ∈ L.toClosedSubmodule)
    (h₂ : ∀ t, C.act (B t x) ∈ L.toClosedSubmodule.symplComp) :
    (∀ t, unitary L t x = B t x) ∧ conjugation L x = C.act x := by
  have h : Bisognano.Crossing L F :=
    ⟨hd,hc,bound hadd hd hc hl (by intro t; rw [hu]; simp),
      fun t => (hl t).symm ▸ h₁ t,fun t => (hu t).symm ▸ h₂ t⟩
  have he : F 0 = x := by
    have he := hl 0
    rw [ofReal_zero,h₀] at he
    exact he
  constructor
  · intro t
    change motion L t x = _
    exact (congrArg (motion L t) he.symm).trans ((h.evolution t).symm.trans (hl t))
  · have ht := hu 0
    rw [ofReal_zero,zero_add,h₀] at ht
    change polar L x = _
    exact (congrArg (polar L) he.symm).trans (h.reflection.symm.trans ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
