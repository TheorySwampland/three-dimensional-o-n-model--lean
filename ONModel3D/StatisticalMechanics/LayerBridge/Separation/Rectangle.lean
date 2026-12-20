module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Topology.PartitionOfUnity

/-! Extend the separated-layer inequalities of os/vector/bridge.md,
lines 21–35 and 61, from products of nonnegative tests to all nonnegative
continuous tests by a partition of unity in the first coordinate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation

open MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space X]

private theorem exists_rectangle_approx (F : C(X × Y,ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset X) (w : X → C(X,ℝ)), (∀ i x, 0 ≤ w i x) ∧
      ∀ x y, |(∑ i ∈ s, w i x * F (i,y)) - F (x,y)| ≤ ε := by
  let U (i : X) := {x : X | ‖F.curry i - F.curry x‖ < ε}
  have ho (i : X) : IsOpen (U i) :=
    isOpen_lt (continuous_const.sub F.curry.continuous).norm continuous_const
  have hu : Set.univ ⊆ ⋃ i, U i := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, ?_⟩
    change ‖F.curry x - F.curry x‖ < ε
    rwa [sub_self, norm_zero]
  obtain ⟨w, hw⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U ho hu
  let s := w.locallyFinite.finite_nonempty_of_compact.toFinset
  refine ⟨s, w, w.nonneg, fun x y => ?_⟩
  have hsum : ∑ i ∈ s, w i x = 1 := by
    refine w.sum_finsupport' (Set.mem_univ x) fun i hi => ?_
    unfold s
    rw [Set.Finite.mem_toFinset]
    exact ⟨x, (w.mem_finsupport x).mp hi⟩
  have ht (i : X) : |w i x * (F (i,y) - F (x,y))| ≤ w i x * ε := by
    by_cases hz : w i x = 0
    · simp [hz]
    have hlt : ‖F.curry i - F.curry x‖ < ε := hw i (subset_closure hz)
    rw [abs_mul, abs_of_nonneg (w.nonneg i x), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (((F.curry i - F.curry x).norm_coe_le_norm y).trans hlt.le) (w.nonneg i x)
  have he : (∑ i ∈ s, w i x * (F (i,y) - F (x,y))) =
      (∑ i ∈ s, w i x * F (i,y)) - F (x,y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ht i).trans_eq ?_)
  rw [← Finset.sum_mul, hsum, one_mul]

variable [SecondCountableTopology Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

theorem le_of_rectangles {μ ν : Measure (X × Y)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : C(X,ℝ), ∀ g : C(Y,ℝ), (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
      (∫ z, f z.1 * g z.2 ∂μ) ≤ ∫ z, f z.1 * g z.2 ∂ν)
    (F : C(X × Y,ℝ)) (hF : ∀ z, 0 ≤ F z) :
    (∫ z, F z ∂μ) ≤ ∫ z, F z ∂ν := by
  let A := {G : C(X × Y,ℝ) | (∫ z, G z ∂μ) ≤ ∫ z, G z ∂ν}
  have hc (m : Measure (X × Y)) [IsFiniteMeasure m] :
      Continuous (fun G : C(X × Y,ℝ) => ∫ z, G z ∂m) :=
    continuousOn_univ.mp (continuousOn_integral_of_compact_support (μ := m)
      (f := fun (G : C(X × Y,ℝ)) z => G z)
      isCompact_univ continuous_eval.continuousOn (fun _ z _ hz => (hz (Set.mem_univ z)).elim))
  have hA : IsClosed A := isClosed_le (hc μ) (hc ν)
  change F ∈ A
  rw [← hA.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨s,w,hw,ha⟩ := exists_rectangle_approx F (half_pos hε)
  let K (i : X) (z : X × Y) := w i z.1 * F (i,z.2)
  have hk (i : X) : Continuous (K i) :=
    ((w i).continuous.comp continuous_fst).mul ((F.curry i).continuous.comp continuous_snd)
  let G : C(X × Y,ℝ) := ⟨fun z => ∑ i ∈ s, K i z, continuous_finsetSum _ fun i _ => hk i⟩
  refine ⟨G, ?_, ?_⟩
  · have he (m : Measure (X × Y)) [IsFiniteMeasure m] :
        (∫ z, G z ∂m) = ∑ i ∈ s, ∫ z, K i z ∂m :=
      integral_finsetSum s fun i _ => (hk i).integrable_of_hasCompactSupport (.of_compactSpace _)
    change (∫ z, G z ∂μ) ≤ ∫ z, G z ∂ν
    rw [he, he]
    exact Finset.sum_le_sum fun i _ => h (w i) (F.curry i) (hw i) (fun y => hF (i,y))
  · rw [dist_comm]
    refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun z => ?_)
      (half_lt_self hε)
    rw [Real.dist_eq]
    exact ha z.1 z.2

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Separation
end
