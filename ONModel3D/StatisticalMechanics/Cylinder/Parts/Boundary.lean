module

public import ONModel3D.StatisticalMechanics.Cylinder.Parts.Load
import Mathlib.Tactic

/-! A discrete divergence over a box depends only on the two faces
per coordinate direction. The same divergence vanishes on the whole
torus, without an injectivity assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts

open Finset MeasureTheory Conditional.Form
open FixedCenter.Large.Sign (Blind)
open LayerBridge.Capacity (Changes)
open Sign (action axis)
open Blocks (load block derivative project flux bond integrable_on)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
    {β h K : ℝ} {p : Site →+ T} {c : Fin N} {d : T → T → ℝ} {w : T → ℝ}
    {f C : (T → Spin N) → T → ℝ} {D : (T → Spin N) → T → T → ℝ}

open FixedCenter.Large.Spectrum (step)
open Blocks (face point)
open Conditional (Bound)

def incoming (β : ℝ) (p : Site →+ T) (h : ℝ) (d : T → T → ℝ) (w : T → ℝ)
    (c : Fin N) (a : Fin 3) (i : T) (σ : T → Spin N) :=
  bond (A d w β p h) c (i-step p a) i σ

theorem boundary_eq (B : Finset T) (σ : T → Spin N) :
    boundary β p h d w c B σ = β * ∑ a : Fin 3, ∑ i ∈ B,
      (incoming β p h d w c a (i+step p a) σ - incoming β p h d w c a i σ) := by
  unfold boundary flux
  rw [← mul_sum,sum_comm]
  simp only [incoming,add_sub_cancel_right]

theorem boundary_univ : boundary β p h d w c univ = 0 := by
  funext σ
  rw [boundary_eq,Pi.zero_apply]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun a _ => ?_)
  rw [sum_sub_distrib,sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight (step p a)) (fun i => incoming β p h d w c a i σ)

namespace Input

variable (H : Input β p h c d w f C D K)

include H

theorem incoming_bound (hK : 0 ≤ K) (a : Fin 3) (i : T) :
    Bound (Ghost.law N β p h) (incoming β p h d w c a i) (2*(K+1)) := by
  let μ := Ghost.law N β p h
  have hu (i : T) : Bound μ (fun σ => A d w β p h σ i) (K+1) :=
    Bound.of_integral (H.continuous_A i) (by positivity) ((H.fourth_cov i).trans
      ((le_add_of_nonneg_right zero_le_one).trans
        (le_self_pow₀ (by linarith) (by decide : (4:ℕ) ≠ 0))))
  have hv (i j : T) : Bound μ (fun σ => A d w β p h σ i * (σ j).val c) (K+1) := by
    have hx := (hu i).mul (X := fun σ => (σ j).val c) (by fun_prop)
      zero_le_one (fun σ => Conditional.spin_le (σ j) c)
    simpa only [one_mul,mul_comm] using hx
  rw [two_mul]
  exact (hv (i-step p a) i).sub (hv i (i-step p a))

theorem boundary_bound (hβ : 0 < β) (hK : 0 ≤ K) {k : ℕ}
    (hi : Set.InjOn p (Typical.cube k : Set Site)) (i : T) :
    (∫ σ, boundary β p h d w c (Blocks.box p i k) σ ^ 4 ∂Ghost.law N β p h) ≤
      (12*β*(K+1))^4 * k^8 := by
  let μ := Ghost.law N β p h
  let x (a : Fin 3) (y : Site) (l : ℕ) := i + p (point a y l)
  let g := incoming β p h d w c
  let v (a : Fin 3) (y : Site) (σ : T → Spin N) := g a (x a y k) σ - g a (x a y 0) σ
  let t (a : Fin 3) (σ : T → Spin N) := ∑ y ∈ face k a, v a y σ
  have ht (a : Fin 3) : Bound μ (t a) (k^2 * (4 * (K+1))) := by
    have hs := Bound.sum (s := face k a) (f := v a) (a := fun _ => 2*(K+1) + 2*(K+1))
      fun y _ => (H.incoming_bound hK a (x a y k)).sub (H.incoming_bound hK a (x a y 0))
    rw [sum_const,nsmul_eq_mul,Blocks.face_card,Nat.cast_pow] at hs
    exact hs.mono (le_of_eq (by ring))
  have hb := (Bound.sum (s := univ) (f := t) (a := fun _ => (k:ℝ)^2 * (4*(K+1)))
    fun a _ => ht a).mul (X := fun _ => β) continuous_const hβ.le
      (fun _ => (abs_of_pos hβ).le)
  have he : boundary β p h d w c (Blocks.box p i k) = fun σ => β * ∑ a, t a σ := by
    funext σ
    rw [boundary_eq]
    exact congrArg (β * ·) (sum_congr rfl fun a _ =>
      Blocks.telescope hi i a (fun j => g a j σ))
  rw [he]
  refine hb.integral.trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  ring

end Input

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Parts
end
