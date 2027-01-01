module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Conformal.Geometry.Scale

/-! Two inverted charts related by a translation and a coordinate mirror give the full primary inversion identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Kelvin

open Critical.Interaction (Kernel Conformal)
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion reflection)
open Stress.Geometry (radius_pos radius_sq radius_mulVec reflection_apply reflection_orthogonal)
open Stress.Insertion.Radial (inv_twice inv_injective inv_radius inv_ne)
open Current.SpinOne (inversion_radius inversion_sub)
open Recovery.Letter.Restart.Symmetry (point)
open scoped Classical

variable {n : ℕ} {δ : ℝ} {K : Kernel 2} {x : Config 2 n} {b y : Point 2}
open Finset

variable {c : Fin n → Fin 2}

structure Moves (K : Kernel 2) (δ : ℝ) : Prop where
  affine : ∀ n (c : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    ∀ (b : Point 2) (t : ℝ), 0 < t →
      K n c (fun i => t • x i + b) = t^(-(n:ℝ)*δ) * K n c x
  reflected : ∀ n (c : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    K n c (point mirror ∘ x) = K n c x
  shifted : ∀ n (c : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
    ∀ b : Point 2, (∀ i, x i ≠ 0) → (∀ i, x i + b ≠ 0) →
      reciprocal K δ c (fun i => x i + b) = reciprocal K δ c x

theorem Moves.translate (h : Moves K δ) (c : Fin n → Fin 2)
    (hx : Function.Injective x) (b : Point 2) :
    K n c (fun i => x i + b) = K n c x := by
  simpa only [one_smul,Real.one_rpow,one_mul] using h.affine n c x hx b 1 one_pos

theorem Moves.invert (h : Moves K δ) (c : Fin n → Fin 2)
    (hx : Function.Injective x) (h₀ : ∀ i, x i ≠ 0) :
    K n c (inversion ∘ x) = (∏ i, radius (x i) ^ (2*δ)) * K n c x := by
  obtain ⟨b,hb,hh,hm⟩ := pole x
  let z := fun i => inversion (x i+b)
  let u := fun i => z i - inversion b
  have hz : Function.Injective z := fun _ _ he => hx (add_right_cancel (inv_injective he))
  obtain ⟨hu,he⟩ := translated_pole hb h₀ hh
  have hr := h.shifted n c z hz (-inversion b) (fun i => inv_ne (hh i))
    (fun i => by rw [← sub_eq_add_neg]; exact hu i)
  have hs : 0 < radius b ^ 2 := pow_pos (radius_pos hb) _
  refine cancel (price_pos δ hu) (pow_pos (Real.rpow_pos_of_pos hs δ) n)
    (price_shift δ hb h₀ hh) ?_
  have h₁ : inversion ∘ z = fun i => x i + b := funext fun i => inv_twice _
  have h₂ : K n c (inversion ∘ u) = (((radius b ^ 2)^δ)^n)⁻¹ * K n c (inversion ∘ x) := by
    have ha := h.affine n c (point mirror ∘ inversion ∘ x)
      ((point mirror).injective.comp (Stress.Insertion.Radial.inv_injective.comp hx)) (-b) _ hs
    rw [h.reflected _ _ _ (Stress.Insertion.Radial.inv_injective.comp hx),scaled hs] at ha
    change K n c (inversion ∘ (fun i => inversion (x i + b) - inversion b)) = _
    rw [he]
    simp only [hm]
    exact ha
  change price δ u * K n c (inversion ∘ u) = price δ z * K n c (inversion ∘ z) at hr
  rw [h₁,h.translate c hx,h₂] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Survey.Kelvin
end
