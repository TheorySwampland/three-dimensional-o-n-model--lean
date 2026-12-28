module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Limit

/-! # Sign symmetry and odd moments of the limiting readings -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

variable {s q : ℕ → ℕ}

private def opposite (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ)
    (f : RealTest) : SpinConfiguration 2 → ℝ :=
  read (Hπ ν s) (active q f) (Law.weight q f)

private theorem opposite_error (ν : ProbabilityMeasure (SpinConfiguration 2))
    (s q : ℕ) (f : RealTest) (σ : SpinConfiguration 2) :
    opposite ν s q f σ - (-1) * Law.reading ν s q f σ =
      (proxy ν s q f (-1) σ - (-1) * Law.reading ν s q f σ) -
      (proxy ν s q f 1 σ - 1 * Law.reading ν s q f σ) := by
  have split (U : Site → SpinConfiguration 2 → ℝ) :
      read U (active q f) (positiveWeight q f 1) σ -
        read U (active q f) (positiveWeight q f (-1)) σ =
          read U (active q f) (Law.weight q f) σ := by
    rw [read, read, read, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_mul, positiveWeight, positiveWeight, ← mul_sub, neg_one_mul, one_mul,
      max_zero_sub_max_neg_zero_eq_self, Law.weight]
  rw [proxy_sub, proxy_sub, neg_neg, opposite, reading_eq]
  linarith only [split (H ν s), split (Hπ ν s)]

private theorem opposite_tendsto (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hf : TestBound f x ε M) :
    Tendsto (fun n => ∫ σ, (opposite ν (s n) (q n) f σ -
      (-1) * Law.reading ν (s n) (q n) f σ)^2 ∂ν.toMeasure) atTop (𝓝 0) := by
  let E := fun t n σ => proxy ν (s n) (q n) f t σ - t * Law.reading ν (s n) (q n) f σ
  have he (t n) : Integrable (fun σ => E t n σ^2) ν.toMeasure :=
    (((proxy_bounded h hs q f t n).sub
      ((reading_bounded h hs q f n).const_mul t)).pow 2).integrable _
  have hlim := ((proxy_tendsto h hs hq hf (-1)).add (proxy_tendsto h hs hq hf 1)).const_mul 2
  rw [zero_add, mul_zero] at hlim
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hlim
  have hm := ((he (-1) n).add (he 1 n)).const_mul 2
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    hm (ae_of_all _ fun σ => ?_)).trans_eq ?_
  · rw [opposite_error]
    change (E (-1) n σ - E 1 n σ)^2 ≤ 2 * (E (-1) n σ^2 + E 1 n σ^2)
    linarith only [sq_nonneg (E (-1) n σ + E 1 n σ)]
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (he _ _) (he _ _)]


/-- The two lattice readings interchanged by a global half-turn have
the same law. Their sum vanishes in mean square, so the limit is symmetric. -/
theorem reading_symmetry (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ) (hf : HasCompactSupport ⇑f) :
    μ.map (fun ω => ω (componentTest 0 f)) = μ.map (fun ω => -ω (componentTest 0 f)) := by
  obtain ⟨ε, M, hb⟩ := testBound_of_compact hf
  have hx := reading_bounded h hs q f
  have hy (n) : Bounded (opposite ν (s n) (q n) f) :=
    (h.bounds _ (hs n)).bounded_read_pi _ _
  have hw := weak_scale hx (Law.measurable_eval f) (hl.weak f) (-1)
  have ht := weak_of_sq (fun n => (hx n).const_mul (-1)) hy
    (measurable_const.mul (Law.measurable_eval f)) hw (opposite_tendsto h hs hq hb)
  have he (n) : ν.map (opposite ν (s n) (q n) f) = ν.map (Law.reading ν (s n) (q n) f) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      opposite, h.turn _ (hs n)]
    exact congrArg (Measure.map · ν.toMeasure) (funext fun σ => (reading_eq _ _ _ _ σ).symm)
  have hh := tendsto_nhds_unique (hl.weak f) (ht.congr he)
  refine hh.trans (congrArg μ.map ?_)
  funext ω
  exact neg_one_mul _

theorem odd_moment_zero (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ)
    (hf : HasCompactSupport ⇑f) (m : ℕ) :
    (∫ ω, (ω (componentTest 0 f))^(2*m+1) ∂μ.toMeasure) = 0 := by
  have he := congrArg (fun ρ : ProbabilityMeasure ℝ => ∫ x, x^(2*m+1) ∂ρ.toMeasure)
    (reading_symmetry h hs hq hl hf)
  have hm : Measurable (fun x : ℝ => x^(2*m+1)) := by fun_prop
  simp only [ProbabilityMeasure.toMeasure_map] at he
  have hn : Measurable (fun ω : SpinField.Field 1 => -ω (componentTest 0 f)) :=
    (Law.measurable_eval f).neg
  rw [integral_map (Law.measurable_eval f).aemeasurable hm.aestronglyMeasurable,
    integral_map hn.aemeasurable hm.aestronglyMeasurable] at he
  simp only [Odd.neg_pow (show Odd (2*m+1) from ⟨m, rfl⟩), integral_neg] at he
  linarith only [he]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
