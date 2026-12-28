module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Criterion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ZeroMoment

/-!
# The limiting pin field

The axial displacement criterion excludes every nonzero subsequential
field law. Conversely, extracting such laws on two observation scales
is enough to prove the criterion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s q : ℕ → ℕ}
    {P : FieldLaw 1} {C : ℝ → ℝ}

namespace Newton

theorem axial_zero (ha : SmallAxis ν) (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop)
    (hp : AxisLimit ν s q C) {r : ℝ} (hr : 0 < r) : weighted C r ≤ 0 := by
  have hh := shrink_ratio hq hr
  have hg := shrink_grows hq hr
  have hl : Tendsto (fun n => (shrink r (q n) : ℝ) *
      D ν (s n) (Pi.single 0 (shrink r (q n) : ℤ))) atTop (𝓝 (weighted C r)) := by
    refine (hh.mul (hp r hr _ hh)).congr' ?_
    filter_upwards [hq.eventually_gt_atTop 0] with n hn
    rw [← mul_assoc, div_mul_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  by_contra! h
  obtain ⟨Q, _, hQ⟩ := ha _ (half_pos h)
  apply (half_lt_self h).not_ge
  refine le_of_tendsto hl ?_
  filter_upwards [hg.eventually_ge_atTop Q, hg.eventually_gt_atTop 0] with n h₁ h₂
  exact (le_div_iff₀' (Nat.cast_pos.mpr h₂)).mp (hQ _ _ (hs n) h₁)

theorem PairLaw.dirac (hc : PairLaw P 0) (hm : Wick.MomentData P) : P = zeroLaw 1 := by
  have hz (f : RealTest) : (∫ ω, (ω (componentTest 0 f))^2 ∂P.toMeasure) = 0 := by
    let a : SpinSpace 1 := EuclideanSpace.single 0 1
    have hm' : Continuous (fun g : RealTest => ∫ ω, (ω (componentTest 0 g))^2 ∂P.toMeasure) := by
      have h := (hm.continuous 2).comp (show Continuous
        (fun g : RealTest => fun _ : Fin 2 => directionTest a g) from
          continuous_pi fun _ => (directionTest a).continuous)
      simpa only [mixedMoment, Function.comp_def, Fin.prod_univ_two, sq] using! h
    refine SchwartzMap.dense_hasCompactSupport.induction
      (P := fun g : RealTest => (∫ ω, (ω (componentTest 0 g))^2 ∂P.toMeasure) = 0)
      ?_ (isClosed_eq hm' continuous_const) f
    intro g hg
    simpa only [sq, zero_mul] using hc g g hg hg
  refine fieldLaw_eq_zero_of_secondMoments (fun f => ?_) ?_
  · simpa only [Fin.prod_univ_two, sq] using hm.integrable 2 (fun _ => f)
  · intro f
    have he := sum_component_project f
    change (∑ i : Fin 1, componentTest (N := 1) i (projectTest (N := 1) i f)) = f at he
    rw [Fin.sum_univ_one] at he
    have he' : componentTest 0 (projectTest 0 f) = f := he
    simpa only [he'] using hz (projectTest 0 f)

end Newton

theorem Law.Limit.zero_of_smallAxis (hl : Law.Limit ν s q P)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (ha : SmallAxis ν) (hs : ∀ n, 1 ≤ s n) (hq : Tendsto q atTop atTop) :
    P = zeroLaw 1 := by
  obtain ⟨C, _, hc, haxis, hd⟩ := Covariance.of_limit hν ht hs hq hl
  have hp := Newton.axis_of_displacement hd
  have hz := Newton.newton_of_edges (a := 0) hc haxis
    fun m b => le_antisymm (Newton.axial_zero ha hs hq hp (Newton.edge_pos m b))
      (Newton.weighted_bound hc (Newton.edge_pos m b)).1
  rw [mul_zero] at hz
  exact hz.dirac hl.moment

theorem smallAxis_of_extraction (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (extract : ∀ (s q : ℕ → ℕ), (∀ n, 1 ≤ s n) → Tendsto q atTop atTop →
      ∃ (φ : ℕ → ℕ) (P : FieldLaw 1), StrictMono φ ∧ Law.Limit ν (s ∘ φ) (q ∘ φ) P) :
    SmallAxis ν := by
  refine Newton.smallAxis_of_limits hν extract ?_ ?_
  · intro _ _ _ hs hq hl
    obtain ⟨C, B, hc, ha, hd⟩ := Covariance.of_limit hν ht hs hq hl
    exact ⟨C, B, hc, ha, Newton.axis_of_displacement hd⟩
  · intro _ _ _ hs hq hl
    exact (Laplace.limit_estimates hν ht hs hq hl).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
