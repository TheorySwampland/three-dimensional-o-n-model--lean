module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Pair.Difference

/-!
# The difference field of the source

Differences of any order in the position of one bond, next to a separated
even word.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.LatticeMaximalCorrelation (shift)
open Critical.Interaction hiding radius
open Scaling
open Mesh.Grid (centered)
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Scaling.Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η g C₀ : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

theorem Extremal.bond_difference (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (hG : Gains ν g C₀) (hg : 1 < g) (hC : 0 < C₀)
    (hc : ∀ i p, functional ν z a b r h (Functional.bondAt i p) = 0) :
    ∀ P : Functional.Word, Functional.Magnetic P → Functional.Separated P →
      Even (Multiset.card P) → ∀ k : ℕ, ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧
      ∀ (i : Fin 3) (u x q : Point 2) (R d : ℝ), d₀ ≤ d → ‖u‖ ≤ R → ‖x‖ ≤ R → d ≤ dist u x →
        2 * k * ‖q‖ ≤ d → |Functional.difference k q (fun u => functional ν z a b r h
          (Functional.bondAt i u + Functional.shift x P)) u| ≤
            C * R ^ 2 * (max 1 ‖q‖ / d) ^ k * d ^ (-(2 + g)) := by
  intro P hP hP' eP k
  obtain ⟨m, l, v, rfl⟩ := Functional.exists_word hP
  have hm : Even m := by simpa [Functional.word] using eP
  have hv := (Functional.word_separated _ _).mp hP'
  have hg₀ : 0 ≤ g := zero_le_one.trans hg.le
  obtain ⟨C, c, hC₁, hc₁, hs⟩ := he.bond_step hν hS hl ht hp hG hg₀ hC hc hm l hv k
  obtain ⟨E, e, hE, he₁, h₀⟩ := he.bond_step hν hS hl ht hp hG hg₀ hC hc hm l hv 0
  refine ⟨C + 2 ^ k * (E * 4 * 2 ^ (2 + g)) * c ^ k, 2 * e, by positivity, by linarith, ?_⟩
  intro i u x q R d hd hu hx hux hq
  let G (p : Point 2) := functional ν z a b r h
    (Functional.bondAt i p + Functional.shift x (Functional.word (.inl ∘ l) v))
  let H := max 1 ‖q‖
  have hH : 1 ≤ H := le_max_left _ _
  have hd₀ : 0 < d := by linarith
  have hdp : 0 < d ^ (-(2 + g)) := Real.rpow_pos_of_pos hd₀ _
  have hdR : d ≤ 2 * R := by
    have h := norm_sub_le u x
    rw [← dist_eq_norm] at h
    linarith
  rcases le_total (c * H) d with hcH | hcH
  · refine (hs i u x q R d hcH hu hx hux hq).trans ?_
    have h : 0 ≤ 2 ^ k * (E * 4 * 2 ^ (2 + g)) * c ^ k := by positivity
    gcongr
    linarith
  -- the plain bound at each point
  have hterm : ∀ t ≤ k, |G (u + (t : ℝ) • q)| ≤ E * 4 * 2 ^ (2 + g) * R ^ 2 * d ^ (-(2 + g)) := by
    intro t htk
    have h₂ : ‖(t : ℝ) • q‖ ≤ k * ‖q‖ := by
      rw [norm_smul, Real.norm_natCast]
      gcongr
    have h₃ := dist_triangle u (u + (t : ℝ) • q) x
    rw [dist_self_add_right] at h₃
    have h₄ := norm_add_le u ((t : ℝ) • q)
    have h := h₀ i (u + (t : ℝ) • q) x 0 (2 * R) (d / 2)
      (by rw [norm_zero, max_eq_left zero_le_one]; linarith) (by linarith) (by linarith)
      (by linarith) (by rw [norm_zero, mul_zero]; positivity)
    have hzero : Functional.difference 0 0 G (u + (t : ℝ) • q) = G (u + (t : ℝ) • q) := by
      simp [Functional.difference]
    change |Functional.difference 0 0 G (u + (t : ℝ) • q)| ≤ _ at h
    rw [hzero, pow_zero, mul_one] at h
    refine h.trans_eq ?_
    rw [Real.div_rpow hd₀.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul]
    ring
  have hone : 1 ≤ c ^ k * (H / d) ^ k := by
    rw [← mul_pow, ← mul_div_assoc]
    exact one_le_pow₀ ((one_le_div hd₀).mpr hcH)
  let N := E * 4 * 2 ^ (2 + g) * R ^ 2 * d ^ (-(2 + g))
  have hN : 0 ≤ N := by positivity
  have hsum : |Functional.difference k q G u| ≤ 2 ^ k * N := by
    calc
      _ ≤ ∑ t ∈ Finset.range (k + 1), (k.choose t : ℝ) * N := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht' => ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
        exact mul_le_mul_of_nonneg_left
          (hterm t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht'))) (Nat.cast_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose k
  calc
    _ ≤ 2 ^ k * N := hsum
    _ ≤ 2 ^ k * N * (c ^ k * (H / d) ^ k) := le_mul_of_one_le_right (by positivity) hone
    _ = 2 ^ k * (E * 4 * 2 ^ (2 + g)) * c ^ k * R ^ 2 * (H / d) ^ k * d ^ (-(2 + g)) := by
      unfold N
      ring
    _ ≤ _ := by
      gcongr
      linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
