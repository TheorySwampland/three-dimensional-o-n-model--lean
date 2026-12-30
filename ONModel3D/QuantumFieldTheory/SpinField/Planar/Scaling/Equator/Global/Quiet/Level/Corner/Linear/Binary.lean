module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Linear.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On a finite factor the sum of relative entropy and ordinary entropy
is linear in the first state. This applies to arbitrary binary mixtures
and to a mixture whose barycentre is the reference vector itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear

open Filter MeasureTheory Set
open Level.Relative
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z Ω : H} {p q s t : ℝ}

/-- The state of z is the indicated positive mixture on M. -/
structure BinaryMix (M : VonNeumannAlgebra H) (p q : ℝ) (x y z : H) : Prop where
  left : 0 < p
  right : 0 < q
  first : ‖x‖ = 1
  second : ‖y‖ = 1
  unit : ‖z‖ = 1
  state : ∀ a ∈ M, expect z a = (p:ℂ) * expect x a + (q:ℂ) * expect y a

theorem BinaryMix.mono (h : BinaryMix N p q x y z) (hle : M ≤ N) : BinaryMix M p q x y z :=
  ⟨h.left,h.right,h.first,h.second,h.unit,fun a ha => h.state a (hle ha)⟩

theorem BinaryMix.flip (h : BinaryMix M p q x y z) : BinaryMix M q p y x z :=
  ⟨h.right,h.left,h.second,h.first,h.unit,fun a ha => (h.state a ha).trans (add_comm ..)⟩

theorem BinaryMix.squared (h : BinaryMix M p q x y z) {a : H →L[ℂ] H} (ha : a ∈ M) :
    ‖a z‖ ^ 2 = p * ‖a x‖ ^ 2 + q * ‖a y‖ ^ 2 := by
  have he := congrArg Complex.re (h.state _ (mul_mem (star_mem ha) ha))
  simp only [Complex.add_re,Complex.re_ofReal_mul,expect_star_mul] at he
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (a z),← inner_self_eq_norm_sq (𝕜 := ℂ) (a x),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) (a y)]
  exact he

theorem BinaryMix.bound (h : BinaryMix M p q x y z) {a : H →L[ℂ] H} (ha : a ∈ M) :
    p * ‖a x‖ ^ 2 ≤ ‖a z‖ ^ 2 := by
  rw [h.squared ha]
  exact le_add_of_nonneg_right (mul_nonneg h.right.le (sq_nonneg _))

theorem BinaryMix.support (h : BinaryMix M p q x y z) : Supported M x z := by
  intro a ha hz
  have hb := h.bound ha
  rw [hz,norm_zero,zero_pow two_ne_zero] at hb
  by_contra hn
  exact (mul_pos h.left (sq_pos_of_pos (norm_pos_iff.mpr hn))).not_ge hb

theorem BinaryMix.finite (h : BinaryMix M p q x y z) :
    FiniteAt M x z ∧ cost M x z ≤ -Real.log p :=
  relative_part h.left h.first h.unit fun _ ha => h.bound ha

theorem Supported.mono (h : Supported N x Ω) (hle : M ≤ N) : Supported M x Ω :=
  fun _ ha => h _ (hle ha)

theorem Supported.chain (h : Supported M x y) (h' : Supported M y Ω) : Supported M x Ω :=
  fun _ ha hz => h _ ha (h' _ ha hz)

theorem BinaryMix.finite_affine (h : BinaryMix M p q x y z)
    (hm : Factor M) (hs : Supported M z Ω) :
    cost M z Ω + factorEntropy z M =
      p * (cost M x Ω + factorEntropy x M) + q * (cost M y Ω + factorEntropy y M) := by
  obtain ⟨m,S,hS⟩ := hm.exists_diagonal Ω
  rw [relative_spectral h.unit hs hS hm,relative_spectral h.first (h.support.chain hs) hS hm,
    relative_spectral h.second (h.flip.support.chain hs) hS hm,mul_neg,mul_neg,← neg_add,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  have he : S.weights z j = p * S.weights x j + q * S.weights y j := h.squared (S.ray j).mem
  rw [he,add_mul,mul_assoc,mul_assoc q]

theorem BinaryMix.finite_donald (h : BinaryMix M p q x y z)
    (hm : Factor M) (hs : Supported M z Ω) :
    p * cost M x Ω + q * cost M y Ω =
      cost M z Ω + (p * cost M x z + q * cost M y z) := by
  have h₁ := h.finite_affine hm hs
  have h₂ := h.finite_affine hm (Ω := z) (fun _ _ h => h)
  have h₀ : cost M z z = 0 := (relative_self M h.unit).2
  linarith only [h₀,h₁,h₂]

theorem BinaryMix.finite_info (h : BinaryMix (join F A) p q x y Ω)
    (hf : Factor F) (ha : Factor A) (hd : Apart F A) :
    p * mutualInfo x F A + q * mutualInfo y F A = mutualInfo Ω F A +
      p * (cost (join F A) x Ω - cost F x Ω - cost A x Ω) +
      q * (cost (join F A) y Ω - cost F y Ω - cost A y Ω) := by
  have : Nontrivial H := ⟨Ω,0,fun he => by simpa [he] using h.unit⟩
  have he {N : VonNeumannAlgebra H} (hn : Factor N) (hle : N ≤ join F A) :
      factorEntropy Ω N = p * (cost N x Ω + factorEntropy x N) +
        q * (cost N y Ω + factorEntropy y N) := by
    have ht := (h.mono hle).finite_affine hn (Ω := Ω) (fun _ _ h => h)
    rwa [show cost N Ω Ω = 0 from (relative_self N h.unit).2,zero_add] at ht
  rw [mutual_eq_entropy h.first hf ha hd,mutual_eq_entropy h.second hf ha hd,
    mutual_eq_entropy h.unit hf ha hd,he hf (le_join_left ..),he ha (le_join_right ..),
    he (hf.join_factor ha hd) le_rfl]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Linear
