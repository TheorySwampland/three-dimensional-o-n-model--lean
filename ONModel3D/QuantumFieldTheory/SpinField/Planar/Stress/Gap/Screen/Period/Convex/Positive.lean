module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Convex.Shift
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel
import Mathlib.Algebra.QuadraticDiscriminant

/-! # Reflection positivity with a fixed set and crossing bonds -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge

namespace Convex

variable {I J : Type}

structure Test (S : Finset I) (F : (I → Circle) → ℝ) : Prop where
  cont : Continuous F
  same : ∀ σ τ, (∀ i ∈ S, σ i = τ i) → F σ = F τ

variable {S : Finset I} {F G : (I → Circle) → ℝ}

theorem Test.sub (hf : Test S F) (hg : Test S G) (t : ℝ) :
    Test S (fun σ => t*F σ-G σ) :=
  ⟨(continuous_const.mul hf.cont).sub hg.cont, fun σ τ h => by
    rw [hf.same σ τ h, hg.same σ τ h]⟩

variable [Fintype I] [Fintype J]

def form (W : (I → Circle) → ℝ) (r : Equiv.Perm I) (F G : (I → Circle) → ℝ) :=
  Twist.average W (fun σ => F σ * G (σ ∘ r))

/-- Integrate the fixed spins once. Conditional on these spins the two
interiors are independent under the reference law. All bonds crossing
the mirror contribute the exponential of a positive dot kernel. -/
theorem positive {W A : (I → Circle) → ℝ} {r : Equiv.Perm I}
    (hr : Function.Involutive r) (hc : ∀ i ∈ S, r i ∈ S → r i = i)
    {β : ℝ} (hb : 0 ≤ β) (hW : Continuous W) (hw : ∀ σ, 0 ≤ W σ)
    (ha : Test S A) {B : J → (I → Circle) → ℝ} (hB : ∀ j, Test S (B j))
    (hfac : ∀ σ, W σ = A σ * A (σ ∘ r) *
      Real.exp (β * ∑ j, B j σ * B j (σ ∘ r)))
    (hf : Test S F) : 0 ≤ form W r F F := by
  classical
  let C := Finset.univ.filter fun i : I => r i = i
  let M (σ : I → Circle) := F σ * F (σ ∘ r) * W σ
  have hM : Continuous M :=
    (hf.cont.mul (hf.cont.comp (continuous_pi fun i => continuous_apply (r i)))).mul hW
  refine div_nonneg (show 0 ≤ ∫ σ, M σ ∂XY.product I from ?_) (integral_nonneg hw)
  rw [← Twist.integral_pinned_one S hM,
    ← Twist.integral_pinned_one C (Twist.continuous_pinned S hM)]
  apply integral_nonneg
  intro c
  let l := Twist.fixAngles C c
  have hl : Continuous l := continuous_curry c (Twist.continuous_fixAngles C)
  let f : C(I → Circle,ℝ) := ⟨fun ξ => F (l ξ) * A (l ξ),
    (hf.cont.comp hl).mul (ha.cont.comp hl)⟩
  let b (j : J) : C(I → Circle,ℝ) := ⟨fun ξ => B j (l ξ), (hB j).cont.comp hl⟩
  refine (ReflectionKernel.integral_nonneg (XY.product I) hb b f).trans_eq ?_
  unfold ReflectionKernel.integral Twist.pinned
  apply integral_congr_ae
  refine ae_of_all _ fun ξ => ?_
  refine Eq.trans ?_ (integral_equiv r (fun ζ => M (Twist.fixAngles S (l ξ) ζ)))
  apply integral_congr_ae
  refine ae_of_all _ fun ζ => ?_

  let σ := Twist.fixAngles S (l ξ) (ζ ∘ r)
  have hx (i : I) (hi : i ∈ S) : σ i = l ξ i := ite_eq_left hi
  have hy (i : I) (hi : i ∈ S) : (σ ∘ r) i = l ζ i := by
    by_cases hri : r i ∈ S
    · have he := hc i hi hri
      rw [Function.comp_apply, he, hx i hi]
      simp only [l,Twist.fixAngles,ite_eq_left (show i ∈ C by simp [C,he])]
    have he : i ∉ C := fun hm => hri ((Finset.mem_filter.mp hm).2.symm ▸ hi)
    simp only [σ,l,Function.comp_apply,Twist.fixAngles,ite_eq_right hri,hr i,ite_eq_right he]
  have hsum : (∑ j, B j σ * B j (σ ∘ r)) = ∑ j, B j (l ξ) * B j (l ζ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hB j).same _ _ hx,(hB j).same _ _ hy]
  change F (l ξ) * A (l ξ) * (F (l ζ) * A (l ζ)) *
    Real.exp (β * ∑ j, B j (l ξ) * B j (l ζ)) = F σ * F (σ ∘ r) * W σ
  rw [hfac,hsum,hf.same _ _ hx,hf.same _ _ hy,ha.same _ _ hx,ha.same _ _ hy]
  ring

end Convex


open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge

namespace Convex

variable {I : Type} [Fintype I] {W F G H : (I → Circle) → ℝ} {S : Finset I}
  {r : Equiv.Perm I}

theorem form_comm (hr : Function.Involutive r) (hw : ∀ σ, W (σ ∘ r) = W σ)
    (F G : (I → Circle) → ℝ) : form W r G F = form W r F G := by
  have he (σ : I → Circle) : (σ ∘ r) ∘ r = σ := funext fun i => congrArg σ (hr i)
  unfold form Twist.average
  congr 1
  have h := integral_equiv r (fun σ => G σ * F (σ ∘ r) * W σ)
  simp only [he,hw] at h
  simpa only [mul_comm (F _) (G _)] using h.symm

theorem form_linear (hw : Continuous W) (r : Equiv.Perm I)
    (hf : Continuous F) (hg : Continuous G) (hh : Continuous H) (t : ℝ) :
    form W r (fun σ => t*F σ-G σ) H = t*form W r F H - form W r G H := by
  have hc : Continuous fun σ : I → Circle => H (σ ∘ r) :=
    hh.comp (continuous_pi fun i => continuous_apply (r i))
  have h₁ : Integrable (fun σ => F σ * H (σ ∘ r) * W σ) (XY.product I) :=
    ((hf.mul hc).mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun σ => G σ * H (σ ∘ r) * W σ) (XY.product I) :=
    ((hg.mul hc).mul hw).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : (t*F σ-G σ)*H (σ ∘ r)*W σ =
      t*(F σ*H (σ ∘ r)*W σ) - G σ*H (σ ∘ r)*W σ := by ring
  unfold form Twist.average
  simp only [he]
  rw [integral_sub (h₁.const_mul t) h₂,integral_const_mul,sub_div,mul_div_assoc]

theorem form_square (hr : Function.Involutive r) (hw : ∀ σ, W (σ ∘ r) = W σ)
    (hW : Continuous W)
    (hn : ∀ X, Test S X → 0 ≤ form W r X X) (hf : Test S F) (hg : Test S G) :
    form W r F G ^ 2 ≤ form W r F F * form W r G G := by
  have h (t : ℝ) :
      0 ≤ form W r F F * (t*t) + (-2*form W r F G)*t + form W r G G := by
    have h₁ := hn _ (hf.sub hg t)
    rw [form_linear hW r hf.cont hg.cont (hf.sub hg t).cont,
      form_comm hr hw _ F, form_comm hr hw _ G,
      form_linear hW r hf.cont hg.cont hf.cont, form_linear hW r hf.cont hg.cont hg.cont,
      form_comm hr hw F G] at h₁
    linarith only [h₁]
  have hh := discrim_le_zero h
  unfold discrim at hh
  linarith only [hh]

end Convex

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
