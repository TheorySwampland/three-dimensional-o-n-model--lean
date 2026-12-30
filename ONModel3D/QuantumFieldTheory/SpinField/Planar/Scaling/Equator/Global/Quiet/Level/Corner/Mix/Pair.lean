module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Mix.Label
import Mathlib.Tactic.Linarith

/-! Two decompositions of the same positive functional. Their total
relative entropy differs exactly by the difference of the two label
informations. All four vectors may have arbitrary norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix

open Filter MeasureTheory Set
open Level.Relative
open Read.Mix (direction norm_direction direction_unit direction_smul direction_tendsto expect_smul)
open Corner.Linear (cost FiniteAt Supported Recovers relative_spectral direction_read recovers)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (score relative)
open UniqueCFT.Entropy.Kosaki (integrand)
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N A B F P Q Z : VonNeumannAlgebra H} {x y z u v Ω : H} {p q s t : ℝ}

open Amplification (Space lift diag put put_norm put_apply inner_put_left diag_put diag_mul
  diag_star diag_mem lift_factor lift_mono decompose mem_lift)


/-- Equal sums of two positive vector functionals. -/
def Together (M : VonNeumannAlgebra H) (x y u v : H) : Prop :=
  ∀ a ∈ M, expect x a + expect y a = expect u a + expect v a

theorem Together.mono (h : Together M x y u v) (hl : N ≤ M) : Together N x y u v :=
  fun a ha => h a (hl ha)

theorem Together.double (h : Together M x y u v) :
    Together (twice M) (copy x) (copy y) (copy u) (copy v) := by
  rintro _ ⟨a,ha,rfl⟩
  rw [expect_copy,expect_copy,expect_copy,expect_copy]
  exact h _ ha

theorem Together.ref (h : Together M x y u v) :
    ∀ a ∈ twice M, expect (direction (pair x y)) a = expect (direction (pair u v)) a := by
  have he : ∀ a ∈ twice M, expect (pair x y) a = expect (pair u v) a := by
    rintro _ ⟨a,ha,rfl⟩
    rw [expect_pair,expect_pair]
    exact h a ha
  have hn : ‖pair x y‖ = ‖pair u v‖ := by
    have ht := congrArg Complex.re (he _ (one_mem _))
    rw [expect_apply,expect_apply,one_apply_eq_self,one_apply_eq_self] at ht
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact ht)
  intro a ha
  simp only [direction,expect_apply,map_smul,inner_smul_left,inner_smul_right,hn]
  rw [← expect_apply,← expect_apply,he a ha]

theorem reading_ref (h : ∀ a ∈ M, expect Ω a = expect z a) (x : H) :
    reading M x Ω = reading M x z := by
  have he : score M (expect (direction x)) (expect Ω) = score M (expect (direction x)) (expect z) := by
    funext t
    unfold score
    apply iSup_congr
    intro a
    rw [h _ (mul_mem a.property (star_mem a.property))]
  rw [reading,reading,cost,cost,relative,relative,he]

private theorem pair_shift (hm : Factor M) (h : Together M x y u v)
    (h₁ : Supported M x Ω) (h₂ : Supported M y Ω)
    (h₃ : Supported M x z) (h₄ : Supported M y z) :
    reading M x Ω + reading M y Ω - (reading M x z + reading M y z) =
      reading M u Ω + reading M v Ω - (reading M u z + reading M v z) := by
  have ht {a : H →L[ℂ] H} (ha : a ∈ M) (hx : a x = 0) (hy : a y = 0) :
      a u = 0 ∧ a v = 0 := by
    have he := congrArg Complex.re (h _ (mul_mem (star_mem ha) ha))
    simp only [Complex.add_re,expect_star_mul,hx,hy,inner_zero_left,Complex.zero_re,
      zero_add] at he
    have hh : 0 = ‖a u‖^2 + ‖a v‖^2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
      exact he
    simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg ‖a u‖) (sq_nonneg ‖a v‖)).mp hh.symm
  obtain ⟨_,R,hr⟩ := hm.exists_diagonal Ω
  obtain ⟨_,S,hs⟩ := hm.exists_diagonal z
  have hw {n : ℕ} (T : Spectrum M (Fin n)) (w : H) :
      (∑ i, T.weights x i * Real.log (T.weights w i)) +
        (∑ i, T.weights y i * Real.log (T.weights w i)) =
      (∑ i, T.weights u i * Real.log (T.weights w i)) +
        ∑ i, T.weights v i * Real.log (T.weights w i) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul,← add_mul]
    exact congrArg (fun t => t * Real.log (T.weights w i)) (congrFun (Read.Mix.mass_eq T h) i)
  have hu := reading_shift (x := u) hm hr hs (fun a ha he =>
    (ht ha (h₁ a ha he) (h₂ a ha he)).1) (fun a ha he =>
    (ht ha (h₃ a ha he) (h₄ a ha he)).1)
  have hv := reading_shift (x := v) hm hr hs (fun a ha he =>
    (ht ha (h₁ a ha he) (h₂ a ha he)).2) (fun a ha he =>
    (ht ha (h₃ a ha he) (h₄ a ha he)).2)
  linarith only [hu,hv,reading_shift hm hr hs h₁ h₃,reading_shift hm hr hs h₂ h₄,hw R Ω,hw S z]

theorem Together.finite (h : Together M x y u v) (hm : Factor M)
    (hx : Supported M x Ω) (hy : Supported M y Ω) :
    reading M x Ω + reading M y Ω - label M x y =
      reading M u Ω + reading M v Ω - label M u v := by
  have hswap {a b : H} : Together M a b b a := fun _ _ => add_comm _ _
  have hs : Supported (twice M) (copy y) (direction (pair x y)) := by
    intro a ha he
    refine (share_admissible M y x).support a ha ?_
    have hp := (hswap (a := x) (b := y)).ref _ (mul_mem (star_mem ha) ha)
    rw [expect_star_mul,expect_star_mul,he,inner_zero_left] at hp
    exact inner_self_eq_zero.mp hp.symm
  have hr := pair_shift (lift_factor _ hm) h.double (support_copy hx) (support_copy hy)
    (share_admissible M x y).support hs
  rw [reading_copy,reading_copy,reading_copy,reading_copy,
    reading_ref (hswap (a := x) (b := y)).ref (copy y),
    reading_ref h.ref (copy u),reading_ref h.ref (copy v),
    reading_ref (hswap (a := u) (b := v)).ref (copy v)] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Mix
