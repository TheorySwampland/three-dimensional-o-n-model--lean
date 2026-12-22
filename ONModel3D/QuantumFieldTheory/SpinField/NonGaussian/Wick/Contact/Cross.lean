module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Reconstruction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointRadon
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CompactControl
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Translation
import Mathlib.Tactic.FinCases

/-! A two-point measure can have mass at zero displacement. Its first
position still has no atoms. To see this uniformly on a fixed compact
window, sum disjoint translates of the pair test inside a larger compact
set and use the order-zero bound on the joint limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact

open Critical Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translateTest translateTest_apply)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
  {μ : FieldLaw 2} {S : MomentFamily 2}

private theorem pair_test (hm : RepresentsMoments μ S) (i : Fin 2) (f g : RealTest) :
    ∃ t : Test 2 2, (∀ x, t x = (f (x 0) * g (x 1) : ℝ)) ∧
      S 2 (fun _ => i) t =
        ((∫ ω, ω (componentTest i f) * ω (componentTest i g) ∂μ.toMeasure : ℝ) : ℂ) := by
  obtain ⟨_, t, ht, he⟩ := hm 2 (fun _ => i) ![f, g]
  exact ⟨t, by simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    using ht, by simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] using he⟩

/-- The two-point moment is nonnegative on any pair of nonnegative tests. -/
theorem pair_nonneg (hν : Mesh.Input ν) (hj : JointMeshLimit ν F a μ S) (i : Fin 2)
    (f g : RealTest) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ ∫ ω, ω (componentTest i f) * ω (componentTest i g) ∂μ.toMeasure := by
  obtain ⟨t, ht, he⟩ := pair_test hj.moments i f g
  have h := hj.joint.re_nonneg hν.positive (fun _ => i) t (fun x => by
    rw [ht, Complex.ofReal_re]
    exact mul_nonneg (hf _) (hg _))
  rwa [he, Complex.ofReal_re] at h

private theorem separated_shifts (n : ℕ) :
    ∃ (v : Fin n → Point 2) (δ : ℝ), 0 < δ ∧ (∀ j, ‖v j‖ ≤ 1) ∧
      ∀ j k, j ≠ k → δ < dist (v j) (v k) := by
  let u := Set.Infinite.natEmbedding _ (Set.Ioo_infinite (zero_lt_one : (0 : ℝ) < 1))
  let v (j : Fin n) : Point 2 := fun _ => (u j.val).val
  have hv : Function.Injective v := by
    intro j k hjk
    exact Fin.val_injective (u.injective (Subtype.ext (congrFun hjk 0)))
  have hs : ∀ᶠ δ : ℝ in 𝓝 0, ∀ j k, j ≠ k → δ < dist (v j) (v k) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
    by_cases h : j = k
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    · exact (eventually_lt_nhds (dist_pos.mpr (hv.ne h))).mono fun _ hlt _ => hlt
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hδ, hsep⟩ := (hpos.and (hs.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨v, δ, hδ, fun j => (pi_norm_const_le _).trans ?_, hsep⟩
  rw [Real.norm_of_nonneg (u j.val).property.1.le]
  exact (u j.val).property.2.le

/-- A subwindow of small diameter has uniformly small pairing with a
fixed compact window. Only the first slot must have small diameter. -/
theorem small_pair (hν : Mesh.Input ν) (hj : JointMeshLimit ν F a μ S) (i : Fin 2)
    (f : RealTest) (hf : ∀ x, 0 ≤ f x) (hc : HasCompactSupport ⇑f) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g : RealTest, (∀ x, 0 ≤ g x) → (∀ x, g x ≤ f x) →
      (∀ x ∈ tsupport ⇑g, ∀ y ∈ tsupport ⇑g, dist x y ≤ δ) →
      (∫ ω, ω (componentTest i g) * ω (componentTest i f) ∂μ.toMeasure) ≤ ε := by
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let K := Set.univ.pi (fun _ : Fin 2 => Metric.closedBall (0 : Point 2) (R+1))
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨C, hC, hb⟩ := hj.joint.compact_control hν.reflected.stationary hν.positive
    hν.pressure hK
  let B := SchwartzMap.seminorm ℝ 0 0 f
  obtain ⟨n, hn⟩ := exists_nat_gt (C * B^2 / ε)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨v, δ, hδ, hv, hsep⟩ := separated_shifts n
  refine ⟨δ, hδ, ?_⟩
  intro g hg hgf hd
  obtain ⟨t, ht, he⟩ := pair_test hj.moments i g f
  let T := ∑ j, translateTest (v j) t
  have hsupport (x : Config 2 2) (j : Fin n) (h : translateTest (v j) t x ≠ 0) :
      g (x 0 + v j) ≠ 0 ∧ f (x 1 + v j) ≠ 0 := by
    rw [translateTest_apply, ht, Ne, Complex.ofReal_eq_zero] at h
    exact mul_ne_zero_iff.mp h
  have hbT (x : Config 2 2) (hx : T x ≠ 0) : x ∈ K ∧ ‖T x‖ ≤ B^2 := by
    change (∑ j, translateTest (v j) t) x ≠ 0 at hx
    rw [sum_apply] at hx
    obtain ⟨j, _, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨hg', hf'⟩ := hsupport x j hj'
    constructor
    · intro k _
      have hfk : f (x k + v j) ≠ 0 := by
        fin_cases k
        · exact ((lt_of_le_of_ne (hg _) hg'.symm).trans_le (hgf _)).ne'
        · exact hf'
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_norm_add_norm_sub' (x k) (x k + v j)).trans
        (add_le_add (hR _ (subset_tsupport _ hfk)) (by simpa using hv j))
    · have heq : T x = translateTest (v j) t x := by
        unfold T
        rw [sum_apply]
        refine Finset.sum_eq_single j (fun k _ hkj => ?_) (by simp)
        by_contra hk
        have hdist := hd _ (subset_tsupport _ (hsupport x k hk).1) _ (subset_tsupport _ hg')
        rw [dist_add_left] at hdist
        exact (hsep k j hkj).not_ge hdist
      rw [heq, translateTest_apply, ht, Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (hg _) (hf _)), sq]
      have hB (y) : f y ≤ B := (le_abs_self _).trans (SchwartzMap.norm_le_seminorm ℝ f y)
      exact mul_le_mul ((hgf _).trans (hB _)) (hB _) (hf _) (apply_nonneg _ _)
  have hbound := hb (fun _ => i) T (B^2) (sq_nonneg _)
    (fun x hx => (hbT x hx).1) (fun x => by
      by_cases hx : T x = 0
      · rw [hx, norm_zero]
        exact sq_nonneg _
      · exact (hbT x hx).2)
  have htr (j : Fin n) : S 2 (fun _ => i) (translateTest (v j) t) = S 2 (fun _ => i) t :=
    hj.joint.translation hν.reflected.stationary hν.positive hν.pressure hj.vanishing
      (fun _ => i) (v j) t _ (translateTest_apply _ _)
  have h := (Complex.re_le_norm _).trans hbound
  simp only [T, map_sum, htr, he, Complex.re_sum, Complex.ofReal_re] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact le_of_mul_le_mul_left (h.trans ((div_lt_iff₀ hε).mp hn).le) hn'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact
end
