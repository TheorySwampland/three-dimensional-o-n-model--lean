module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LatticeCorrelation
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Products of local tests determine a continuous function

A function is continuous near one configuration. If it integrates to
zero against every product of smooth tests supported near the
respective positions, it vanishes there.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open QFTInfra.Foundation MeasureTheory Critical
open scoped Topology ContDiff

variable {n : ℕ} {A : Config 2 n → ℝ} {y : Config 2 n} {δ : ℝ}

private theorem pos_contra (hδ : 0 < δ) (hA : ContinuousOn A (Metric.ball y δ))
    (h : ∀ φ : Fin n → RealTest, (∀ k, HasCompactSupport ⇑(φ k)) →
      (∀ k, tsupport ⇑(φ k) ⊆ Metric.ball (y k) δ) → (∫ x, A x * ∏ k, φ k (x k)) = 0) :
    ¬0 < A y := by
  intro hp
  have hy : Metric.ball y δ ∈ 𝓝 y := Metric.ball_mem_nhds y hδ
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp
    (((hA.continuousAt hy).tendsto.eventually_const_lt hp).and hy)
  let ρ := min ε δ / 2
  have hm : 0 < min ε δ := lt_min hε hδ
  have hρ : 0 < ρ := half_pos hm
  have hρ' : ρ < min ε δ := half_lt_self hm
  let β (k : Fin n) : ContDiffBump (y k) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let φ (k : Fin n) : RealTest := (β k).hasCompactSupport.toSchwartzMap (β k).contDiff
  have hφ (k : Fin n) (x : Point 2) : φ k x = β k x := rfl
  have hts (k : Fin n) : tsupport ⇑(φ k) = Metric.closedBall (y k) ρ := (β k).tsupport_eq
  let F : Config 2 n → ℝ := fun x => A x * ∏ k, φ k (x k)
  have hz (x : Config 2 n) (hx : x ∉ Metric.closedBall y ρ) : ∏ k, φ k (x k) = 0 := by
    rw [Metric.mem_closedBall, dist_pi_le_iff hρ.le] at hx
    push Not at hx
    obtain ⟨k, hk⟩ := hx
    exact Finset.prod_eq_zero (Finset.mem_univ k) ((β k).zero_of_le_dist hk.le)
  have hsub : Metric.closedBall y ρ ⊆ Metric.ball y (min ε δ) :=
    Metric.closedBall_subset_ball hρ'
  have hsupp : Function.support F ⊆ Metric.closedBall y ρ := fun x hx => by
    by_contra hn
    exact hx (by simp only [F, hz x hn, mul_zero])
  have hc : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall y ρ) hsupp
  have hP : Continuous fun x : Config 2 n => ∏ k, φ k (x k) :=
    continuous_finsetProd _ fun k _ => (φ k).continuous.comp (continuous_apply k)
  have hF : Continuous F := by
    refine ContinuousOn.continuous_of_tsupport_subset (s := Metric.ball y δ)
      (hA.mul hP.continuousOn) Metric.isOpen_ball ?_
    refine (closure_minimal hsupp Metric.isClosed_closedBall).trans (hsub.trans ?_)
    exact Metric.ball_subset_ball (min_le_right _ _)
  have hn : 0 ≤ F := by
    intro x
    by_cases hx : x ∈ Metric.closedBall y ρ
    · exact mul_nonneg (hs (Metric.ball_subset_ball (min_le_left _ _) (hsub hx))).1.le
        (Finset.prod_nonneg fun k _ => (β k).nonneg)
    · change 0 ≤ F x
      simp only [F, hz x hx, mul_zero, le_refl]
  have hv : F y ≠ 0 := by
    have h₁ : ∏ k, φ k (y k) = 1 := Finset.prod_eq_one fun k _ =>
      (β k).one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hρ).le)
    simp only [F, h₁, mul_one]
    exact hp.ne'
  refine (hF.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc hn hv).ne' (h φ ?_ fun k => ?_)
  · exact fun k => (β k).hasCompactSupport
  · rw [hts]
    exact Metric.closedBall_subset_ball (hρ'.trans_le (min_le_right _ _))

theorem zero_of_tests (hδ : 0 < δ) (hA : ContinuousOn A (Metric.ball y δ))
    (h : ∀ φ : Fin n → RealTest, (∀ k, HasCompactSupport ⇑(φ k)) →
      (∀ k, tsupport ⇑(φ k) ⊆ Metric.ball (y k) δ) → (∫ x, A x * ∏ k, φ k (x k)) = 0) :
    A y = 0 := by
  refine le_antisymm (not_lt.mp (pos_contra hδ hA h)) (not_lt.mp fun hn => ?_)
  refine pos_contra (A := fun x => -A x) hδ hA.neg (fun φ hc hs => ?_) (neg_pos.mpr hn)
  simp only [neg_mul]
  rw [integral_neg, h φ hc hs, neg_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
