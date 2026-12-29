module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Update.Normalize.Equation

/-! Cross-products of conditional and raw one-letter rows satisfy
the same triangular equation in either order. The coefficientwise
velocity then fixes each product from the common initial value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference Reference.LocalTest Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion Meet.Reading.Orbit.Insertion.Variation
open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type*} [DecidableEq ι] {J : Type*} [Fintype J]

namespace LetterFlow

private theorem radial_product {p q : ℝ → Row ι hk}
    (hp : ∀ d, Radial d.degree (fun s => p s d))
    (hq : ∀ d, Radial d.degree (fun s => q s d)) (d : ι →₀ ℕ) :
    Radial d.degree (fun s => convolve (p s) (q s) d) := by
  refine Radial.sum (antidiagonal d) (u := fun a s => times (p s a.1) (q s a.2)) ?_
  intro a ha
  have h := (hp a.1).times (hq a.2)
  rwa [← map_add,mem_antidiagonal.mp ha] at h

private theorem zero_solution {p v : ℝ → Row ι hk}
    (hp : ∀ d, Radial d.degree (fun s => p s d))
    (hz : p 0 = 0) (hv : ∀ t, v t 0 = 0)
    (he : ∀ t d, velocity (fun s => p s d) t = convolve (p t) (v t) d)
    (t : ℝ) : p t = 0 := by
  have h (d : ι →₀ ℕ) (s : ℝ) : p s d = 0 := by
    induction d using WellFoundedLT.induction generalizing s with
    | ind d ih =>
      refine ((hp d).eq_zero_value ?_ s).trans ?_
      · intro u
        rw [he,convolve]
        refine sum_eq_zero fun a ha => ?_
        by_cases hz : a.2 = 0
        · rw [hz,hv]
          exact map_zero (multiply _)
        have hl : a.1 < d := (lt_add_of_pos_right _ (pos_of_ne_zero hz)).trans_eq
          (mem_antidiagonal.mp ha)
        rw [ih _ hl u,times_comm]
        exact map_zero (multiply _)
      rw [hz]
      rfl
  exact funext fun d => h d t

variable (e : Estimates hk) (p r v : J → ℝ → Row ι hk)

omit [Fintype J] in
include e in
private theorem factor_velocity (T : ℝ → Row ι hk) (x y : J)
    (hp : ∀ d, Radial d.degree (fun t => p x t d))
    (hr : ∀ d, Radial d.degree (fun t => r y t d))
    (h₁ : ∀ t, (fun d => velocity (fun s => p x s d) t) =
      convolve (p x t) (v x t - T t))
    (h₂ : ∀ t, (fun d => velocity (fun s => r y s d) t) = convolve (r y t) (v y t))
    (t : ℝ) (d : ι →₀ ℕ) :
    velocity (fun s => convolve (p x s) (r y s) d) t =
      convolve (convolve (p x t) (r y t)) (v x t - T t + v y t) d := by
  rw [convolve_velocity hp hr,h₁ t,h₂ t]
  have hj (a b z : Row ι hk) : convolve a (b+z) = convolve a b + convolve a z := by
    rw [convolve_comm,convolve_add,convolve_comm b,convolve_comm z]
  rw [hj,convolve_comm (convolve (p x t) (v x t - T t)),← convolve_assoc e,
    convolve_comm (r y t) (p x t),← convolve_assoc e]
  rfl

end LetterFlow

open LetterFlow

theorem normalized (e : Estimates hk) (p r v : J → ℝ → Row ι hk)
    (hp : ∀ x d, Radial d.degree (fun t => p x t d))
    (hr : ∀ x d, Radial d.degree (fun t => r x t d))
    (hunit : ∀ t (d : ι →₀ ℕ), (∑ x, p x t d) = if d = 0 then ⟨_,regular_one e⟩ else 0)
    (horigin : ∀ x d, p x 0 d = r x 0 d)
    (hv : ∀ x t, v x t 0 = 0)
    (hcross : ∀ x y t, convolve (p y t) (fun d => velocity (fun s => p x s d) t) -
        convolve (p x t) (fun d => velocity (fun s => p y s d) t) =
      convolve (convolve (p x t) (p y t)) (v x t - v y t))
    (hvelocity : ∀ x t, (fun d => velocity (fun s => r x s d) t) = convolve (r x t) (v x t))
    (x : J) (t : ℝ) : r x t = convolve (p x t) (∑ y, r y t) := by
  let T (s : ℝ) := ∑ y, convolve (p y s) (v y s)
  have ha (s : ℝ) : ∑ y, (fun d => velocity (fun u => p y u d) s) = (0 : Row ι hk) := by
    funext d
    rw [Finset.sum_apply,← Radial.velocity_sum univ (u := fun y u => p y u d)
      (fun y _ => hp y d)]
    simp_rw [hunit]
    exact velocity_const _ _
  have h₁ (y : J) (s : ℝ) :
      (fun d => velocity (fun u => p y u d) s) = convolve (p y s) (v y s - T s) :=
    centered e (fun z => p z s) (fun z => v z s) _ (hunit s) (ha s)
      (fun j k => hcross j k s) y
  have hpair (y : J) : convolve (p x t) (r y t) = convolve (p y t) (r x t) := by
    let a (s : ℝ) := convolve (p x s) (r y s) - convolve (p y s) (r x s)
    let z (s : ℝ) := v x s - T s + v y s
    have hz (s : ℝ) : z s 0 = 0 := by
      have hu : T s 0 = 0 := by
        simp only [T,Finset.sum_apply,convolve]
        refine sum_eq_zero fun j _ => sum_eq_zero fun a ha => ?_
        have ha₂ : a.2 = 0 := le_antisymm (le_add_self.trans_eq (mem_antidiagonal.mp ha))
          zero_le
        rw [ha₂,hv]
        exact map_zero (multiply _)
      unfold z
      rw [Pi.add_apply,Pi.sub_apply,hv,hv,hu,sub_zero,add_zero]
    have ha₀ : a 0 = 0 := by
      unfold a
      rw [funext (horigin x),funext (horigin y),convolve_comm,sub_self]
    have hh (d : ι →₀ ℕ) : Radial d.degree (fun s => a s d) :=
      (radial_product (hp x) (hr y) d).sub (radial_product (hp y) (hr x) d)
    have he (s : ℝ) (d : ι →₀ ℕ) :
        velocity (fun u => a u d) s = convolve (a s) (z s) d := by
      unfold a z
      simp only [Pi.sub_apply]
      rw [(radial_product (hp x) (hr y) d).velocity_sub (radial_product (hp y) (hr x) d),
        factor_velocity e p r v T x y (hp x) (hr y) (h₁ x) (hvelocity y),
        factor_velocity e p r v T y x (hp y) (hr x) (h₁ y) (hvelocity x),
        show v y s - T s + v x s = v x s - T s + v y s by
          rw [sub_add_eq_add_sub,add_comm,← sub_add_eq_add_sub],
        convolve_comm (_ - _),convolve_sub,convolve_comm _ (convolve (p x s) _),
        convolve_comm _ (convolve (p y s) _)]
      rfl
    exact sub_eq_zero.mp (zero_solution hh ha₀ hz he t)
  rw [sum_right]
  simp_rw [hpair]
  rw [← sum_left]
  exact (unit_left e (∑ y, p y t) (by simpa only [Finset.sum_apply] using hunit t) (r x t)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
