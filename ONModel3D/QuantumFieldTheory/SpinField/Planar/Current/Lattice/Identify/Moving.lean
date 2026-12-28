module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Smear

/-!
# Lattice readings at moving bonds

The reading of a bond against windows converges to the smeared kernel at
the limit of the bond. For windows translated by a small vector, every
bond near this vector gives almost the value at the origin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Current.Lattice.Bound (IsLimit)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_image placeTest_compact
  placeTest_support)
open Stress.Shear.Net.Window (mass)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {α : ℕ → Spacing} {G : Mixed} {i : Fin 3} {g a : Block}
    {q x : Point 2} {e : ℝ} {Δ : ℝ}

theorem reading_tendsto (hS : IsRawField S) (hG : IsLimit ν z α G) (hα : Vanishing α)
    (h : Clear g q) (i : Fin 3) {p : ℕ → Site}
    (hp : Tendsto (fun k => location (α k) (p k)) atTop (𝓝 q)) :
    Tendsto (fun k => reading ν S z (α k) g i (p k)) atTop (𝓝 (smear G i g q)) := by
  obtain ⟨r, hr, -, hi⟩ := h.exists_tube
  let D := ∫ y, |mass g.f y|
  have hD : 0 ≤ D := integral_nonneg fun _ => abs_nonneg _
  have t₁ := sites_tendsto h.compact hα (integrand_continuous hG h i) fun y hy => by
    rw [hy, zero_mul]
  have t₂ := sites_tendsto h.compact hα (mass_continuous g).abs fun y hy => by rw [hy, abs_zero]
  have t₃ : Tendsto (fun k => reading ν S z (α k) g i (p k) -
      ∑ x ∈ sites h.compact (α k), (α k).val ^ (g.n * 3) *
        (mass g.f (location (α k) ∘ x) * fiber G i g q (location (α k) ∘ x))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun e he => ?_
    have he' : 0 < e / (D + 1) / 4 := by positivity
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hG.uniform hα (single_label i g.l) []
        (tube_compact h.compact q r) hi) _ he', hp.eventually (fiber_near hG h i he'),
      hp.eventually (Metric.closedBall_mem_nhds q hr), t₂.eventually_le_const (lt_add_one D)]
      with k h₁ h₂ h₃ h₄
    rw [Real.dist_eq, sub_zero, reading_expand hS z (α k) h.compact, ← Finset.sum_sub_distrib]
    have hb : ∀ x ∈ sites h.compact (α k),
        |(α k).val ^ (g.n * 3) * mass g.f (location (α k) ∘ x) *
            latticeCorrelation ν (observable z) (α k) (single_label i g.l) (Fin.cons (p k) x) -
          (α k).val ^ (g.n * 3) *
            (mass g.f (location (α k) ∘ x) * fiber G i g q (location (α k) ∘ x))| ≤
        (α k).val ^ (g.n * 3) * |mass g.f (location (α k) ∘ x)| * (e / (D + 1) / 2) := by
      intro x _
      have hα₀ : 0 < (α k).val := (α k).property
      rw [← mul_assoc, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hα₀.le _)]
      by_cases hm : mass g.f (location (α k) ∘ x) = 0
      · simp [hm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hv : (Fin.cons (location (α k) (p k)) (location (α k) ∘ x) : Config 2 (g.n + 1)) ∈
          tube g q r := ⟨h₃, mass_inside hm⟩
      have hc : Scaling.Collision.cell (α k) ∘
          (Fin.cons (location (α k) (p k)) (location (α k) ∘ x) : Config 2 (g.n + 1)) =
          Fin.cons (p k) x := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · exact cell_location _ _
        · exact cell_location _ _
      have e₁ := h₁ _ hv
      have e₂ := h₂ _ (mass_inside hm)
      simp only [forwardDifferences, partialDerivatives, List.foldr_nil, hc, Real.dist_eq] at e₁
      change |fiber G i g (location (α k) (p k)) (location (α k) ∘ x) - _| < _ at e₁
      rw [abs_lt] at e₁
      rw [abs_le] at e₂ ⊢
      constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hb)).trans_lt ?_
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right h₄ (by positivity)).trans_lt ?_
    have hD' : D + 1 ≠ 0 := by positivity
    rw [show (D + 1) * (e / (D + 1) / 2) = e / 2 by field_simp]
    exact half_lt_self he
  have h := t₃.add t₁
  rw [zero_add] at h
  exact h.congr fun k => sub_add_cancel _ _

/-- The unit of length. -/
def one : Spacing := ⟨1, one_pos⟩

theorem place_one (Δ : ℝ) (x : Point 2) (f : RealTest) (y : Point 2) :
    placeTest Δ one x f (y + x) = f y := by
  have h := placeTest_image Δ one x f y
  rwa [show one.val = 1 from rfl, one_smul, Real.one_rpow, one_mul] at h

theorem Clear.shift (h : Clear a (q - x)) (Δ : ℝ) : Clear (a.place Δ one x) q := by
  have hs (j) {y : Point 2} (hy : y ∈ tsupport ⇑(placeTest Δ one x (a.f j))) :
      y - x ∈ tsupport ⇑(a.f j) := by
    obtain ⟨u, hu, rfl⟩ := placeTest_support Δ one x (h.compact j) hy
    change (1 : ℝ) • u + x - x ∈ _
    rwa [one_smul, add_sub_cancel_right]
  refine ⟨fun j => placeTest_compact _ _ _ (h.compact j), fun j k hjk => ?_, fun j hj =>
    h.away j (hs j hj)⟩
  exact Set.disjoint_left.mpr fun y h₁ h₂ =>
    Set.disjoint_left.mp (h.separate hjk) (hs j h₁) (hs k h₂)

theorem smear_shift (hν : IsFreeBoundaryState betaChi ν) (hα : Vanishing α) (hG : IsLimit ν z α G)
    (h : Clear a (q - x)) (Δ : ℝ) (i : Fin 3) :
    smear G i (a.place Δ one x) q = smear G i a (q - x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 a.n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin a.n => (volume : Measure (Point 2)))
  refine (integral_add_right_eq_self (μ := (volume : Measure (Config 2 a.n)))
    (fun y : Config 2 a.n => mass (a.place Δ one x).f y * fiber G i (a.place Δ one x) q y)
    (fun _ => x)).symm.trans ?_
  refine integral_congr_ae (.of_forall fun y => ?_)
  have hm : mass (a.place Δ one x).f (y + fun _ => x) = mass a.f y :=
    Finset.prod_congr rfl fun j _ => place_one Δ x (a.f j) (y j)
  refine (congrArg (· * fiber G i (a.place Δ one x) q (y + fun _ => x)) hm).trans ?_
  dsimp only
  by_cases hy : mass a.f y = 0
  · rw [hy, zero_mul, zero_mul]
  refine congrArg (_ * ·) ?_
  have he : (Fin.cons q (y + fun _ => x) : Config 2 (a.n + 1)) =
      fun j => x + (Fin.cons (q - x) y : Config 2 (a.n + 1)) j := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (add_sub_cancel x q).symm
    · exact add_comm _ _
  change G (a.n + 1) (single_label i a.l) (Fin.cons q (y + fun _ => x)) = _
  rw [he]
  exact limit_shift hν hα hG _ (h.injective (mass_inside hy)) x

/-- Bonds near a small displacement, against windows with this displacement. -/
theorem reading_near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hG : IsLimit ν z α G) (hα : Vanishing α) (h : Clear a 0) (Δ : ℝ) (i : Fin 3) (v : Point 2)
    (he : 0 < e) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ᶠ k in atTop, ∀ p : Site,
      location (α k) p ∈ Metric.closedBall (ρ • v) ρ →
        |reading ν S z (α k) (a.place Δ one (ρ • v)) i p - smear G i a 0| ≤ e := by
  have hs := Metric.tendsto_nhds.mp (smear_continuousAt hG h i) (e / 2) (half_pos he)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp (hs.and h.eventually)
  have hρ : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ < δ := eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ)
  filter_upwards [hρ] with ρ hρ
  by_contra hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose p hp hlt using hbad
  obtain ⟨q, hq, ψ, hψ, hl⟩ := (isCompact_closedBall (ρ • v) ρ).tendsto_subseq hp
  have hq' : dist (q - ρ • v) 0 < δ := by
    rw [dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_closedBall.mp hq).trans_lt hρ
  obtain ⟨h₁, h₂⟩ := hd hq'
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have ht := reading_tendsto hS (hG.along hφψ) (hα.comp hφψ) (h₂.shift Δ) i
    (p := p ∘ ψ) hl
  rw [smear_shift hν hα hG h₂ Δ i] at ht
  have hc := (ht.sub_const (smear G i a 0)).abs.eventually_lt_const
    (show |smear G i a (q - ρ • v) - smear G i a 0| < e by
      rw [Real.dist_eq] at h₁
      exact h₁.trans (half_lt_self he))
  obtain ⟨k, hk⟩ := hc.exists
  exact (hlt (ψ k)).not_gt hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
