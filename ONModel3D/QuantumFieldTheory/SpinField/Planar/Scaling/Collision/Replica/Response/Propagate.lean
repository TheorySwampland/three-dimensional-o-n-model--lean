module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step.Barrier
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Comparison
import Mathlib.Analysis.Calculus.MeanValue

/-! Positivity for endpoint/finite.md on an arbitrary box of residual radii.
A one-sided differential inequality suffices, so the moving label may have
extra nonnegative stopping terms at every radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response

open Filter NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Endpoint.Fold

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {R : Flow I} {Q : I → ℝ}

namespace Propagates

/-- Decreasing a single radius never leaves the chosen box. Thus a
weighted lower bound for every charge and every possible moving label
improves by a factor of two within that same box. -/
private theorem improve (h : Propagates g R) (hQ : Q ≤ 1) (l : List I)
    (hs : ∀ r, 0 ≤ r → r ≤ Q → ∀ p a, 0 ≤ R r p (l.erase a))
    {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ r, 0 ≤ r → r ≤ Q → ∀ p a, -(C * Step.weight g r) ≤ R r p (a::l))
    (r : I → ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ Q) (p : XY.Charge I) (a : I) :
    -(C / 2 * Step.weight g r) ≤ R r p (a::l) := by
  let u := Function.update r a
  let f := fun t => R (u t) p (a::l) + C / 2 * Step.weight g (u t)
  choose d hd hlow using h.growth r p a l
  have hf (t : ℝ) : HasDerivAt f (d t + Step.rate g * (C * Step.weight g (u t))) t :=
    (hd t).add (Step.deriv_weight g r a t C)
  have hmon : MonotoneOn f (Set.Icc 0 (r a)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (r a))
      (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
      (f' := fun t => d t + Step.rate g * (C * Step.weight g (u t)))
      (fun t _ => (hf t).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ := interior_subset ht
    have hu : 0 ≤ u t := Sector.update_nonneg h₀ a ht₀
    have hv : u t ≤ Q := (Sector.update_le r a ht₁).trans h₁
    have hw : 0 ≤ C * Step.weight g (u t) := mul_nonneg hc (Real.exp_pos _).le
    have hg := Step.terms_lower g p l a hw (hs _ hu hv p a) (hm _ hu hv)
    have ht' : t ≤ 1 := ht₁.trans ((h₁.trans hQ) a)
    have hh := mul_le_of_le_one_left (mul_nonneg (Step.rate_nonneg g) hw) ht'
    have hder : t * (-(Step.rate g * (C * Step.weight g (u t)))) ≤ d t :=
      (mul_le_mul_of_nonneg_left hg ht₀).trans (hlow t hu (hv.trans hQ))
    linarith only [hder,hh]
  have hz : 0 ≤ f 0 := by
    simp only [f,u,h.zero,zero_add]
    exact mul_nonneg (by positivity) (Real.exp_pos _).le
  have hfin := hz.trans (hmon (Set.left_mem_Icc.mpr (h₀ a)) (Set.right_mem_Icc.mpr (h₀ a))
    (h₀ a))
  simpa only [f,u,Function.update_eq_self,neg_le_iff_add_nonneg] using hfin

private theorem cons (h : Propagates g R) (hQ : Q ≤ 1) (l : List I)
    (hs : ∀ r, 0 ≤ r → r ≤ Q → ∀ p a, 0 ≤ R r p (l.erase a))
    (r : I → ℝ) (h₀ : 0 ≤ r) (h₁ : r ≤ Q) (p : XY.Charge I) (a : I) :
    0 ≤ R r p (a::l) := by
  choose C hc hb using fun i => h.bounded (i::l)
  let M := ∑ i, C i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hc i
  have hbound (n : ℕ) : ∀ u, 0 ≤ u → u ≤ Q → ∀ q i,
      -(M * (1/2:ℝ)^n * Step.weight g u) ≤ R u q (i::l) := by
    induction n with
    | zero =>
      intro u hu hu' q i
      rw [pow_zero,mul_one]
      have hi : C i ≤ M := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
      exact (neg_le_neg (hi.trans (le_mul_of_one_le_right hM (Step.weight_one g hu)))).trans
        (hb i u hu (hu'.trans hQ) q)
    | succ n ih =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact h.improve hQ l hs (by positivity) ih
  have ht := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul M).mul_const (Step.weight g r)).neg
  rw [mul_zero,zero_mul,neg_zero] at ht
  exact le_of_tendsto' ht fun n => hbound n r h₀ h₁ p a

/-- Nonnegative empty words imply positivity for all charge words.
Only empty words at radii at most Q are needed. -/
theorem nonneg (h : Propagates g R) (h0 : 0 ≤ Q) (h1 : Q ≤ 1)
    (hb : ∀ r, 0 ≤ r → r ≤ Q → ∀ p, 0 ≤ R r p []) (p : XY.Charge I) (l : List I) :
    0 ≤ R Q p l := by
  suffices H : ∀ n : ℕ, ∀ m : List I, m.length ≤ n →
      ∀ r, 0 ≤ r → r ≤ Q → ∀ q, 0 ≤ R r q m from H _ l le_rfl Q h0 le_rfl p
  intro n
  induction n with
  | zero =>
    intro m hm
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hm)]
    exact hb
  | succ n ih =>
    rintro (_|⟨a,m⟩) hm
    · exact hb
    · intro r hr hr' q
      exact h.cons h1 m (fun u hu hu' b i =>
        ih _ (List.length_erase_le.trans (Nat.le_of_succ_le_succ hm)) u hu hu' b) r hr hr' q a

end Propagates
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response
