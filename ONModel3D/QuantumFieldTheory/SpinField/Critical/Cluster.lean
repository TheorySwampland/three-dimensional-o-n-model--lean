module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CompactCluster
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointLimit
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CommonReflection

/-! Full Schwartz clustering of joint labelled moments. Weighted
approximation of each block is uniform in the displacement, so compact
support can be removed one block at a time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor clusterTensor_apply spatialAtInfinity eventually_spatialAtInfinity_iff)
open scoped Topology

variable {N : ℕ+} {n m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}

private theorem cluster_dense (F : Test 2 n → Point 2 → ℂ) {b : Test 2 n → ℝ}
    (hb : Tendsto b (𝓝 0) (𝓝 0))
    (hbound : ∀ f g v, ‖F f v - F g v‖ ≤ b (f - g))
    (hlim : ∀ g : Test 2 n, HasCompactSupport ⇑g → Tendsto (F g) (cocompact (Point 2)) (𝓝 0))
    (f : Test 2 n) : Tendsto (F f) (cocompact (Point 2)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht : Tendsto (fun g => f - g) (𝓝 f) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := f)).sub (tendsto_id (α := Test 2 n) (x := 𝓝 f))
  have hs : ∀ᶠ g in 𝓝 f, b (f-g) < ε/2 := (hb.comp ht).eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨g,hg,hg'⟩ := SchwartzMap.dense_hasCompactSupport.inter_nhds_nonempty hs
  filter_upwards [Metric.tendsto_nhds.mp (hlim g hg) (ε/2) (half_pos hε)] with v hv
  have hfg := lt_of_le_of_lt (hbound f g v) hg'
  rw [← dist_eq_norm] at hfg
  exact (dist_triangle _ (F g v) _).trans_lt ((add_lt_add hfg hv).trans_eq (add_halves _))

/-- The limit holds in every direction, before restriction to spatial
translations in the OS axioms. -/
theorem JointConvergence.tendsto_clusterGap (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a)
    (l : Fin n → Fin N) (q : Fin m → Fin N) (f : Test 2 n) (g : Test 2 m) :
    Tendsto (clusterGap M l q f g) (cocompact (Point 2)) (𝓝 0) := by
  have ht : IsTranslationInvariant ν := hr.stationary
  apply cluster_dense (fun u => clusterGap M l q u g)
    (b := fun u => 4 * Real.sqrt (Critical.wordSquare M l u * Critical.wordSquare M q g))
  · simpa using (((h.wordSquare_zero ht hp he l).mul_const (Critical.wordSquare M q g)).sqrt.const_mul 4)
  · intro u w v
    rw [← clusterGap_sub_left]
    exact h.clusterGap_le ht hp he ha _ _ _ _ _
  intro u hu
  apply cluster_dense (clusterGap M l q u)
    (b := fun w => 4 * Real.sqrt (Critical.wordSquare M l u * Critical.wordSquare M q w))
  · simpa using (((h.wordSquare_zero ht hp he q).const_mul (Critical.wordSquare M l u)).sqrt.const_mul 4)
  · intro w z v
    rw [← clusterGap_sub_right]
    exact h.clusterGap_le ht hp he ha _ _ _ _ _
  exact fun w hw => h.compact_cluster hr hp he ha l q u w hu hw

private theorem spatial_cocompact : spatialAtInfinity ≤ cocompact (Point 2) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_id', ← tendsto_norm_atTop_iff_cobounded]
  apply tendsto_atTop.mpr
  intro b
  rw [eventually_spatialAtInfinity_iff]
  refine ⟨2 * |b| + 1, by positivity, fun v _ hv => ?_⟩
  have h (i : Fin 2) : (v i.succ) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i.succ) 2
  rw [Fin.sum_univ_two] at hv
  change b ≤ ‖v‖
  by_contra! hlt
  have hsq := pow_le_pow_left₀ (norm_nonneg v) (hlt.le.trans (le_abs_self b)) 2
  nlinarith [h 0,h 1,abs_nonneg b]

theorem JointConvergence.cluster (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a)
    (n m : ℕ) (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f : Test 2 n) (g : Test 2 m) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : Point 2, v 0 = 0 →
      R ^ 2 < ∑ i : Fin 2, (v i.succ) ^ 2 →
      ∀ t : Test 2 (n+m),
        (∀ x, t x = f (fun i => x (Fin.castAdd m i)) * g (fun j => x (Fin.natAdd n j) - v)) →
        ‖M (n+m) (Fin.append l q) t - M n l f * M m q g‖ < ε := by
  have ht := (h.tendsto_clusterGap hr hp he ha l q f g).mono_left spatial_cocompact
  obtain ⟨R,hR,hb⟩ := eventually_spatialAtInfinity_iff.mp (Metric.tendsto_nhds.mp ht ε hε)
  refine ⟨R,hR,fun v hv hv' t htest => ?_⟩
  have ht' : t = clusterTensor f g v := SchwartzMap.ext htest
  rw [ht']
  simpa only [dist_zero_right,clusterGap] using hb v hv hv'

/-- With the lattice maximal correlation input, proper rotations are
the sole remaining continuum symmetry needed for this OS multiplet. -/
theorem JointConvergence.os_of_rotation (h : JointConvergence ν a M jointFilter)
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a) {μ : FieldLaw N}
    (hm : RepresentsMoments μ M)
    (hrot : ∀ (n : ℕ) (l : Fin n → Fin N) (Q : Matrix (Fin 3) (Fin 3) ℝ),
      Q.transpose * Q = 1 → Q.det = 1 → ∀ f g : Test 2 n,
      (∀ x, g x = f (fun i => Q.mulVec (x i))) → M n l g = M n l f) :
    IsOSMultiplet M :=
  h.os_of_rotation_cluster hr.stationary hp he hr.cubic
    (timeReflection_of_axis (hr.axis 0 0)) ha hm hrot (h.cluster hr hp he ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
