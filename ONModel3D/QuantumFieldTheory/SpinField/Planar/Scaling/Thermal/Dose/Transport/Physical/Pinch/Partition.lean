module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Weak
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Iterate the reset on the remaining part of the vacuum. Each extracted term still
tests every contraction in a common disk after conjugation by the term. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Geometry.Wedge (Flow Motion conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra
open Filter Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : E} {l : Flow (Motion E)} {p : ℝ → E →L[ℂ] E} {M : ℝ → VonNeumannAlgebra E}
    {B : Set (E →L[ℂ] E)} {J : Conjugation E}

namespace Grain
variable (G : Grain Ω l p M B)
include G

private theorem compressed {A : E →L[ℂ] E} {r : ℝ} (hr : 0 < r)
    (ha : ∀ X ∈ M r, ‖X‖ ≤ 1 → A * (star X * X) * A ∈ B)
    {t : ℝ} (ht : 0 ≤ t) {X : E →L[ℂ] E}
    (hX : X ∈ M (Real.exp (-t) * r)) (hn : ‖X‖ ≤ 1) :
    lowered l t A * (star X * X) * lowered l t A ∈ B := by
  let u := (l (-t)).conjStarAlgEquiv
  have hY : u.symm X ∈ M r := by
    rw [← G.dilate _ _ hr] at hX
    exact UniqueCFT.Geometry.Wedge.mem_conjugate.mp hX
  have hy : ‖u.symm X‖ ≤ 1 := (StarAlgEquiv.norm_map u.symm X).trans_le hn
  have hz := G.shrink t ht _ (ha _ hY hy)
  change u (A * (star (u.symm X) * u.symm X) * A) ∈ B at hz
  rwa [map_mul, map_mul, map_mul, map_star, StarAlgEquiv.apply_symm_apply] at hz

/-- A finite partition with a small remainder. The square of the remainder fades, and
so do the squares of the terms after multiplication by local contractions. -/
theorem parts (hd : DenseRange (p 1)) (hm : Monotone M) {η : ℝ} (hη : 0 < η) :
    ∃ (n : ℕ) (s : ℝ), 0 < s ∧ ∃ (R : E →L[ℂ] E) (f : Fin n → E →L[ℂ] E),
      R + ∑ i, f i = 1 ∧ ‖R Ω‖ ≤ η ∧ Fading Ω l p (star R * R) ∧
      ∀ i, ∀ X ∈ M s, ‖X‖ ≤ 1 → Fading Ω l p (star (X * f i) * (X * f i)) := by
  obtain ⟨A,hA,hs,_,ha,hc,r,hr,hw⟩ := G.reset
  let q := 1 - (⟪Ω, A Ω⟫_ℂ).re / 2
  have hq : 0 ≤ q := by
    have h₁ := ha Ω
    rw [G.unit] at h₁
    unfold q
    linarith [sq_nonneg ‖Ω - A Ω‖]
  have hq' : q < 1 := by unfold q; linarith
  have h (n : ℕ) : ∃ s > (0:ℝ), ∃ (R : E →L[ℂ] E) (f : Fin n → E →L[ℂ] E),
      R + ∑ i, f i = 1 ∧ ‖R Ω‖ ^ 2 ≤ q ^ n ∧ R ∈ Submodule.span ℂ B ∧ star R ∈ Submodule.span ℂ B ∧
      ∀ i, ∀ X ∈ M s, ‖X‖ ≤ 1 → star (X * f i) * (X * f i) ∈ Submodule.span ℂ B := by
    induction n with
    | zero =>
      refine ⟨1,one_pos,1,Fin.elim0,by simp,?_,Submodule.subset_span G.one,?_,fun i => i.elim0⟩
      · rw [one_apply_eq_self,G.unit,one_pow,pow_zero]
      · rw [star_one]
        exact Submodule.subset_span G.one
    | succ n ih =>
      obtain ⟨s,hsp,R,f,he,hn,hR,hR',hf⟩ := ih
      obtain ⟨t,ht,hdim⟩ := (G.fade _ hA).reduce hd ha hc (R Ω)
      let P := lowered l t A
      have hP : P ∈ Submodule.span ℂ B := Submodule.subset_span (G.shrink t ht A hA)
      have hPs : star P = P := (map_star (l (-t)).conjStarAlgEquiv A).symm.trans
        (congrArg (l (-t)).conjStarAlgEquiv hs)
      refine ⟨min s (Real.exp (-t) * r), lt_min hsp (by positivity), R - P * R,
        Fin.cons (P * R) f, ?_, ?_, sub_mem hR (G.span_mul hP hR), ?_, ?_⟩
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc, sub_add_cancel, he]
      · rw [pow_succ' q]
        exact hdim.trans (mul_le_mul_of_nonneg_left hn hq)
      · rw [star_sub,star_mul,hPs]
        exact sub_mem hR' (G.span_mul hR' hP)
      · intro i X hX hx
        cases i using Fin.cases with
        | zero =>
          have h₁ := G.compressed hr hw ht (hm (min_le_right _ _) hX) hx
          have h₂ := G.span_mul (G.span_mul hR' (Submodule.subset_span h₁)) hR
          simp only [Fin.cons_zero,star_mul,hPs,mul_assoc]
          simpa only [P,mul_assoc] using h₂
        | succ i =>
          rw [Fin.cons_succ]
          exact hf i X (hm (min_le_left _ _) hX) hx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (pow_pos hη 2) hq'
  obtain ⟨s,hsp,R,f,he,hrn,hR,hR',hf⟩ := h n
  exact ⟨n,s,hsp,R,f,he,(sq_le_sq₀ (norm_nonneg _) hη.le).mp (hrn.trans hn.le),
    G.span_fading (G.span_mul hR' hR), fun i X hX hx => G.span_fading (hf i X hX hx)⟩

end Grain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
