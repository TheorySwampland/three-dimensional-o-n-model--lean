module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Noise

/-! An exact factor of a finite experiment inherits the conditional-pair comparison, including null fibers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random

open Finset WordJet
open Magnetic.Word.Cross (Push Reads)
open scoped Classical

variable {Ω Ξ B I J : Type} [Fintype Ω] [Fintype Ξ] [Fintype I] [Fintype J]
    {q : Ω → ℝ} {r : Ξ → ℝ} {b : Ω → B} {σ : Ω → Ω → Ω} {δ : ℝ}

open WordJet.Shield (mix total twin)
variable {f : Ω → Ξ} {a : Ξ → B} {τ : Ξ → Ξ → Ξ}

theorem mass_eq (h : Push q r f) (a : Ξ → B) (x : Ω) :
    Shield.mass univ q (a ∘ f) x = Shield.mass univ r a (f x) := by
  have hm := h (fun y => if a y = a (f x) then 1 else 0)
  simpa only [Shield.mass,Function.comp_apply,sum_filter,mul_ite,mul_one,mul_zero] using hm

theorem push_total (h : Push q r f) (a : Ξ → B) (G : Ξ → Ξ → ℝ) :
    total univ q (a ∘ f) (fun x y => G (f x) (f y)) = total univ r a G := by
  let W := fun x y => if a y = a x then (Shield.mass univ r a x)⁻¹ * G x y else 0
  have ht := h (fun x => ∑ y, r y * W x y)
  have hi (x) := h (W (f x))
  have he : (∑ x, q x * (∑ y, q y * W (f x) (f y))) =
      ∑ x, r x * (∑ y, r y * W x y) := by
    simp_rw [hi]
    exact ht
  refine (Eq.trans ?_ he).trans ?_
  · simp only [total,twin,Shield.kernel,mass_eq h,Function.comp_apply,mul_sum,W]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> ring
  simp only [total,twin,Shield.kernel,mul_sum,W]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by split <;> ring

theorem push_mix (h : Push q r f) (he : ∀ x y, a (f x) = a (f y) →
    f (σ x y) = τ (f x) (f y)) (hm : mix univ q (a ∘ f) σ δ) :
    mix univ r a τ δ := by
  intro T ht G hG
  specialize hm T ht (fun x y => G (f x) (f y)) (fun x y => hG _ _)
  rw [push_total h] at hm
  rw [← push_total h a (fun x y => G (τ x y) (τ y x))]
  refine le_trans (le_of_eq ?_) hm
  congr 2
  refine Shield.total_congr fun x _ y _ hxy => ?_
  rw [he x y hxy,he y x hxy.symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Random
end
