module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Pin

/-!
# Freezing a magnetic test in the innermost ball

The remainder gains one power of the contact radius. No angular
cancellation or asymptotic expansion of the kernel enters this step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
variable {n : ℕ} {B d : ℝ} {f : Fin n → SpinTest 2} {A : Point 2 → Tensor}

namespace Slice.Leg

def ball (k : Fin n) (r : ℝ) : Set (Config 2 (n+1)) := {Y | ‖Y k.succ - Y 0‖ ≤ r}

theorem measurable_ball (k : Fin n) (r : ℝ) : MeasurableSet (ball k r) :=
  measurableSet_le ((measurable_pi_apply k.succ).sub (measurable_pi_apply 0)).norm
    measurable_const

def cutDifference (f : Fin n → SpinTest 2) (A : Point 2 → Tensor) (k : Fin n) (r : ℝ) :
    Coeff n :=
  fun l b => (ball k r).indicator (difference f A k l b)

theorem supported_cutDifference (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A)
    (hd : 0 ≤ d) :
    ∃ L : Set (Config 2 (n+1)), ∃ U : ℝ, IsCompact L ∧ 0 < U ∧
      ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ k, Supported L (d*u) (U*u) (cutDifference f A k (d*u)) := by
  obtain ⟨L,_,hL,_,hw⟩ := testWeight_window hf hA
  obtain ⟨R,hR⟩ := hL.isBounded.exists_norm_le
  obtain ⟨C,hC,hc⟩ := difference_lipschitz f hA
  refine ⟨Metric.closedBall 0 (R+d), C*d+1, isCompact_closedBall _ _, by positivity, ?_⟩
  intro u hu hu' k l b
  have hcont := continuous_testWeight hA (continuous_const (y := (1 : ℝ))) f l b
  have hm : Continuous (difference f A k l b) :=
    hcont.sub (hcont.comp (pin_continuous k))
  refine ⟨hm.aestronglyMeasurable.indicator (measurable_ball k (d*u)),?_⟩
  intro Y hY
  have hmem : Y ∈ ball k (d*u) := by
    by_contra h
    exact hY (Set.indicator_of_notMem h _)
  have hy : ‖Y k.succ - Y 0‖ ≤ d*u := hmem
  unfold cutDifference at hY ⊢
  rw [Set.indicator_of_mem hmem] at hY ⊢
  refine ⟨?_,(hc k l b Y).trans ?_,k,hy⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hS (Z : Config 2 (n+1)) (hz : testWeight f A (fun _ => 1) l b Z ≠ 0) :
        ‖Z‖ ≤ R :=
      hR _ (hw (fun _ => 1) l b Z (by simp) hz).1
    by_cases hz : testWeight f A (fun _ => 1) l b Y = 0
    · have hn : testWeight f A (fun _ => 1) l b (pin k Y) ≠ 0 := by
        intro he
        exact hY (by simp [difference, hz, he])
      exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (hS _ hn)
        ((pin_dist k Y).trans (hy.trans (mul_le_of_le_one_right hd hu'))))
    · exact (hS _ hz).trans (le_add_of_nonneg_right hd)
  · refine (mul_le_mul_of_nonneg_left hy hC.le).trans ?_
    rw [add_mul, mul_assoc]
    exact le_add_of_nonneg_right (by positivity)

/-- Only the test at label `k` is evaluated at the center. The displaced
pair, spectator coordinates and angular weights are unchanged. -/
def frozen (K : Kernel 2) (Δ B : ℝ) (t : Spacing) (f : Fin n → SpinTest 2)
    (A : Point 2 → Tensor) (k : Fin n) : Config 2 (n+1) → ℝ :=
  reading K Δ B t (fun l b => testWeight f A (fun _ => 1) l b ∘ pin k)

theorem reading_cutDifference (K : Kernel 2) (Δ B : ℝ) (t : Spacing) (f : Fin n → SpinTest 2)
    (hA : IsWindow A) (k : Fin n) (r : ℝ) :
    reading K Δ B t (cutDifference f A k r) = (ball k r).indicator (fun Y =>
      magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) (Y 0, Fin.tail Y) -
        frozen K Δ B t f A k Y) := by
  classical
  let m : Config 2 (n+1) → ℝ := (ball k r).indicator (fun _ => 1)
  have he : cutDifference f A k r = (fun l b => m * difference f A k l b) := by
    ext l b Y
    by_cases hy : Y ∈ ball k r <;> simp [cutDifference, m, hy]
  ext Y
  rw [he, reading_mul, difference, reading_sub, reading_test K Δ B t f hA Y]
  by_cases hy : Y ∈ ball k r <;> simp [m, hy, frozen]

theorem freeze_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Spacing, t.val ≤ 1 → ∀ u : ℝ, t.val ≤ u → u ≤ 1 →
      ∀ k : Fin n,
        let F := fun Y : Config 2 (n+1) =>
          magneticSplitDensity K Δ B f A (Real.sqrt 2 * t.val) (Y 0, Fin.tail Y) -
            frozen K Δ B t f A k Y
        IntegrableOn F (ball k (d*u)) ∧
          (∫ Y in ball k (d*u), |F Y|) ≤ C * u * (u / t.val)^3 := by
  obtain ⟨L,U,hL,hU,hw⟩ := supported_cutDifference hf hA hd
  obtain ⟨C,hC,hc⟩ := absolute_reading hν hS h B hL hd
  refine ⟨U*C,by positivity,?_⟩
  intro t ht u hu hu' k F
  have hu0 := t.property.trans_le hu
  obtain ⟨hi,hle⟩ := hc t ht u hu (U*u) (mul_pos hU hu0) _ (hw u hu0 hu' k)
  rw [reading_cutDifference K Δ B t f hA k (d*u)] at hi hle
  refine ⟨(integrable_indicator_iff (measurable_ball k _)).mp hi,?_⟩
  rw [← integral_indicator (measurable_ball k _)]
  refine le_trans (le_of_eq ?_) (hle.trans_eq (by ring))
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  by_cases hy : Y ∈ ball k (d*u) <;> simp [hy,F]

end Slice.Leg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
