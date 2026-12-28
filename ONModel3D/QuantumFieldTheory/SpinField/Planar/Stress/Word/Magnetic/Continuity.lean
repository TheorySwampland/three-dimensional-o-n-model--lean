module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Magnetic.Spatial

/-!
# Magnetic readings at nearby centers

Use a regular auxiliary unit only to compare pairs of representatives.
All conclusions retain the original mesh and the given magnetic unit.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Scaling.Collision Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open NonGaussian.Harmonic.Magnetic (mesh)
open scoped Topology

namespace Magnetic

variable {ν : State} {S : LatticeFamily} {μ : FieldLaw 2} {z : UnitFn}
    {a : ℕ → Spacing} {n : ℕ} {x x' : ℕ → Fin n → Site} {y : Config 2 n}

/-- At distinct limiting centers any two moving representatives differ by a term
tending to zero. This includes the original, possibly discontinuous, unit. -/
theorem rigid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasFullLimit ν S) (h : HasFieldLimit atBot (law ν S z) μ)
    (l : Fin n → Fin 2) (hi : Function.Injective y) (ha : Vanishing a)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y))
    (hx' : Tendsto (fun k => position (a k) ∘ x' k) atTop (𝓝 y)) :
    Tendsto (fun k => (z (a k)).val ^ n * spinMoment ν l (x k) -
      (z (a k)).val ^ n * spinMoment ν l (x' k)) atTop (𝓝 0) := by
  obtain ⟨w, _, _, hw, hg, _⟩ := exists_unit hν hS hf
  refine tendsto_of_subseq_tendsto fun u hu => ?_
  have hau : Vanishing (a ∘ u) := ha.comp hu
  obtain ⟨φ, v, r, hφ, hv, hr, ht⟩ := dyadic_subsequence hau
  have huφ : Tendsto (u ∘ φ) atTop atTop := hu.comp hφ.tendsto_atTop
  have hdy : Function.Injective (fun i => r • y i) := by
    intro i j hij
    exact hi (smul_right_injective _ hr.ne' hij)
  have hl := lift_of_ratio (a := a ∘ (u ∘ φ)) (x := x ∘ (u ∘ φ)) ht (hx.comp huφ)
  have hl' := lift_of_ratio (a := a ∘ (u ∘ φ)) (x := x' ∘ (u ∘ φ)) ht (hx'.comp huφ)
  have hdiff := dyadic_rigid hw.toRegular.separated l hv hdy hl hl'
  obtain ⟨s, hs⟩ := ratio_to_dyadic hS h hw hg (hau.subseq hφ) hv hr ht
  have hm := (hs.pow n).mul hdiff
  rw [mul_zero] at hm
  refine ⟨φ, hm.congr fun k => ?_⟩
  have hne : (w (mesh (v k))).val ^ n ≠ 0 := pow_ne_zero _ (w (mesh (v k))).property.ne'
  simp only [Function.comp_apply, div_pow, mul_sub, ← mul_assoc, div_mul_cancel₀ _ hne]

/-- A single physical neighborhood works for all sites in the tuple, eventually
on the prescribed mesh. -/
theorem near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : HasFullLimit ν S) (h : HasFieldLimit atBot (law ν S z) μ)
    (l : Fin n → Fin 2) (hi : Function.Injective y) (ha : Vanishing a)
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ u : Fin n → Site,
      (∀ i, dist (position (a k) (u i)) (y i) ≤ δ) →
        |(z (a k)).val ^ n * spinMoment ν l u - (z (a k)).val ^ n * spinMoment ν l (x k)| ≤ ε := by
  by_contra hn
  let r (j : ℕ) : ℝ := 1 / (j + 1 : ℝ)
  have hb (j : ℕ) : ∃ k ≥ j, ∃ u : Fin n → Site,
      (∀ i, dist (position (a k) (u i)) (y i) ≤ r j) ∧
      ε < |(z (a k)).val ^ n * spinMoment ν l u -
        (z (a k)).val ^ n * spinMoment ν l (x k)| := by
    by_contra! hg
    exact hn ⟨r j, by unfold r; positivity, eventually_atTop.mpr ⟨j, hg⟩⟩
  choose v hv u hu hu' using hb
  have ht : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_id
  have hl : Tendsto (fun j => position (a (v j)) ∘ u j) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_iff_dist_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => hu j i)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hr := rigid hν hS hf h l hi (a := a ∘ v) (x := u) (x' := x ∘ v)
    (ha.comp ht) hl (hx.comp ht)
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hr ε hε).exists
  rw [Real.dist_eq, sub_zero] at hj
  exact (hu' j).not_ge hj.le

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
