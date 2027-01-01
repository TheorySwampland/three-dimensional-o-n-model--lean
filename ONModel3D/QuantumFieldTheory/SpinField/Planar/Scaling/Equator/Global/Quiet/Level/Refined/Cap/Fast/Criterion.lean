module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Difference.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From expensively prepared compact vectors and a geometric approximation to real continuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast


open Filter Real
open Read.Mix (direction norm_direction direction_unit)
open Blend (loss loss_pos Polynomial Affine Price)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {Y Z W : H →L[ℂ] H}
    {k C A ε P : ℝ} {m n : ℕ} {f : H → ℝ}

variable {d t : ℝ}

open Set
variable {X : ℝ → H} {u : ℝ} {g : ℝ → ℝ}

def StableAt (M : VonNeumannAlgebra H) (Ω : H) (f : H → ℝ) (x : H) : Prop :=
  ∀ {v : ℕ → H} {b : ℝ}, (∀ n, ‖v n‖ = 1) → (∀ n, Prepares M Ω (v n) b) →
    Tendsto v atTop (𝓝 x) → Tendsto (fun n => f (v n)) atTop (𝓝 (f x))

structure Test (M : VonNeumannAlgebra H) (Ω : H) (f : H → ℝ) (P : ℝ) (m : ℕ) : Prop where
  affine : Affine M Ω f
  bound : Polynomial M Ω f P m
  stable : ∀ x, ‖x‖ = 1 → StableAt M Ω f x

theorem Test.sample (h : Test M Ω f (P^n) m) (hp : 1 ≤ P) (q : Ready M Ω x A)
    (hs : Scale A P ε t m n k) :
    ∃ Y ∈ M.commutant, ‖Y Ω‖ = 1 ∧ ‖x - Y Ω‖ ≤ t^n ∧
      exp (-(A*(5*k)))^2*‖Y‖ ≤ t^n ∧ |f x - f (Y Ω)| ≤ ε^n := by
  have hk := hs.large
  obtain ⟨V,hv,hy,hl⟩ := q.sequence (by linarith only [hk] : 1 ≤ k)
  have he := tail h.bound h.affine (by positivity) q.one hk hs.degree hv
    (h.stable x q.unit (fun i => (hv i).unit) hy hl)
  have hw := hv 0
  rw [Nat.cast_zero,add_zero] at hw
  refine ⟨V 0,hw.remote,hw.unit,hw.error.trans hs.error,?_,he.trans hs.tail⟩
  refine (mul_le_mul_of_nonneg_left hw.norm (sq_nonneg _)).trans ?_
  rw [sq,← exp_add,← exp_add]
  exact (exp_le_exp.mpr (show -(A*(5*k)) + -(A*(5*k)) + 3*A*k ≤ -k by
    linarith only [hk,le_mul_of_one_le_left (by linarith only [hk] : 0 ≤ k) q.one])).trans
    ((le_mul_of_one_le_left (exp_pos _).le one_le_two).trans hs.error)

def Local (M : VonNeumannAlgebra H) (Ω : H) (X : ℝ → H) (g : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ U ∈ 𝓝 u, ∃ A : ℝ, (∀ s ∈ U, Ready M Ω (X s) A) ∧
    ∀ ε ∈ Ioo (0:ℝ) 1, ∃ P : ℝ, 1 ≤ P ∧ ∃ m : ℕ, ∀ᶠ n : ℕ in atTop,
      ∃ f, Test M Ω f (P^n) m ∧ ∀ s ∈ U, |g s - f (X s)| ≤ ε^n

theorem Local.criterion (h : Local M Ω X g u) : Difference.Criterion M Ω X g u := by
  intro ε hε
  obtain ⟨U,hU,A,ha,hh⟩ := h
  have he : ε/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos hε.1,by linarith only [hε.2]⟩
  obtain ⟨P,hp,m,hm⟩ := hh (ε/2) he
  refine ⟨2*P,by linarith only [hp],fun t ht => ⟨U,hU,?_⟩⟩
  filter_upwards [hm,select A m hp he.1 ht.1,eventually_ge_atTop 1] with n hf hs hn
  obtain ⟨f,hf,hg⟩ := hf
  obtain ⟨k,hk⟩ := hs
  have hA := (ha u (mem_of_mem_nhds hU)).one
  have hv : 1 ≤ A*(5*k) := one_le_mul_of_one_le_of_one_le hA (by linarith only [hk.large])
  refine ⟨f,exp (-(A*(5*k))),hf.affine,?_,fun s h => ?_⟩
  · intro Y hY
    exact (hf.bound.price hf.affine (by positivity) hv Y hY).trans
      (mul_le_mul_of_nonneg_right hk.price (by positivity))
  obtain ⟨Y,hY,hy,h₁,h₂,h₃⟩ := hf.sample hp (ha s h) hk
  refine ⟨Y,hY,hy,h₁,h₂,(abs_sub_le _ _ _).trans ((add_le_add (hg _ h) h₃).trans ?_)⟩
  rw [← two_mul,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hn)
    (pow_nonneg hε.1.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast
end
