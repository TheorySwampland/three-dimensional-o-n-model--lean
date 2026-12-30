module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Binary
import UniqueCFT.Entropy.FiniteChain.Assembly
import UniqueCFT.Entropy.FiniteChain.Fusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional entropy of a finite factor is concave for a binary
mixture. The commuting partner can be arbitrary. In the variational
integral, averaging the finite factor uses the same matrix units for
all three states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event

open MeasureTheory Set
open Corner.Linear
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P F : VonNeumannAlgebra H} {x y z : H} {p q t : ℝ} {n : ℕ}

private theorem invariant (e d : Chart F n) (hn : n ≠ 0) (ρ : Form H) :
    e.average ρ = d.average ρ := by
  refine Eq.trans ?_ (e.average_absorb d le_rfl hn ρ)
  apply LinearMap.ext
  intro X
  change ρ (e.erase X) = ρ (d.erase (e.erase X))
  rw [d.erase_fixed hn (e.erase_commutes X)]

private theorem identify (e : Chart F n) (hn : n ≠ 0) (hx : ‖x‖ = 1) (hd : Apart F P) :
    IntegrableOn (integrand (score (join F P) (expect x) (e.average (expect x)))) (Ioi 0) ∧
    relative (join F P) (expect x) (e.average (expect x)) =
      mutualInfo x F P - factorEntropy x F + Real.log n := by
  obtain ⟨d,hd'⟩ := Chart.exists_diagonal_chart x e
  rw [invariant e d hn]
  exact d.relative_average hx hn hd' hd

private theorem lower (e : Chart F n) (hn : n ≠ 0) (x : H) (ht : 0 < t) (X : ↥(join F P)) :
    2 * (expect x X.val).re -
      (t * (expect x (star X.val * X.val)).re + (e.average (expect x) (X.val * star X.val)).re)
       ≤ score (join F P) (expect x) (e.average (expect x)) t := by
  have he : (inner ℂ (X.val x) (X.val x)).re = ‖X.val x‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (X.val x)
  rw [e.score_eq x P hn ht,e.average_expect_penalty,expect_star_mul,he,expect_apply,
    ← e.uniform_total]
  exact Finset.sum_le_sum fun i _ => e.uniformObjective_le i ht
    (mul_mem (le_join_left _ _ (e.unit_mem i i)) X.property)

private theorem convex (h : BinaryMix (join F P) p q x y z)
    (e : Chart F n) (hn : n ≠ 0) (hd : Apart F P) (ht : 0 < t) :
    score (join F P) (expect z) (e.average (expect z)) t ≤
      p * score (join F P) (expect x) (e.average (expect x)) t +
      q * score (join F P) (expect y) (e.average (expect y)) t := by
  refine ciSup_le fun X => ?_
  have h₁ := mul_le_mul_of_nonneg_left (lower e hn x ht X) h.left.le
  have h₂ := mul_le_mul_of_nonneg_left (lower e hn y ht X) h.right.le
  have he : e.average (expect z) (X.val * star X.val) =
      (p:ℂ) * e.average (expect x) (X.val * star X.val) +
      (q:ℂ) * e.average (expect y) (X.val * star X.val) :=
    h.state _ (le_join_right _ _ (e.erase_mem hn hd (mul_mem X.property (star_mem X.property))))
  rw [he,h.state _ X.property,h.state _ (mul_mem (star_mem X.property) X.property)]
  simp only [Complex.add_re,Complex.re_ofReal_mul]
  linarith only [h₁,h₂]

theorem concave (h : BinaryMix (join F P) p q x y z) (hf : Factor F) (hd : Apart F P) :
    p * (factorEntropy x F - mutualInfo x F P) +
      q * (factorEntropy y F - mutualInfo y F P) ≤ factorEntropy z F - mutualInfo z F P := by
  obtain ⟨n,hn,⟨e₀⟩⟩ := hf
  let e : Chart F n := e₀
  have hm : p+q = 1 := by
    have hs := h.squared (one_mem _)
    simpa only [one_apply_eq_self,h.unit,h.first,h.second,one_pow,mul_one] using hs.symm
  let R := fun w : H => score (join F P) (expect w) (e.average (expect w))
  obtain ⟨hx,ex⟩ := identify e hn h.first hd
  obtain ⟨hy,ey⟩ := identify e hn h.second hd
  obtain ⟨hz,ez⟩ := identify e hn h.unit hd
  have hg : (∫ t in Ioi (0 : ℝ), integrand (R z) t) ≤
      ∫ t in Ioi (0 : ℝ), p * integrand (R x) t + q * integrand (R y) t := by
    refine integral_mono_ae hz ((hx.const_mul p).add (hy.const_mul q)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simp only [integrand,R]
    linarith only [convex h e hn hd ht,congrArg (fun a => a*(1/(1+t))) hm]
  dsimp only [R] at hg
  rw [integral_add (hx.const_mul p) (hy.const_mul q),integral_const_mul,integral_const_mul] at hg
  change relative (join F P) (expect z) (e.average (expect z)) ≤
    p * relative (join F P) (expect x) (e.average (expect x)) +
    q * relative (join F P) (expect y) (e.average (expect y)) at hg
  rw [ez,ex,ey] at hg
  linarith only [hg,congrArg (fun a => a * Real.log n) hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Event
end
