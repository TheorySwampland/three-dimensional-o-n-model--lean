module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Subsequence
import Mathlib.Tactic.Choose

/-! Pass to a sequence away from two exceptional points, preserving
finitely many observations and the common estimates. No sequence
converging to the chosen ultrafilter is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Cap
open Equator.Quiet.Sphere (chord)

def offSites (z : Point 2) := {q : Point 2 | q ≠ 0 ∧ q ≠ z}

theorem kernel_sequence {ι X : Type*} [MetricSpace X] {l : Filter ι} [l.NeBot]
    {H : ι → Chart} {K : Point 2 → ℝ} {z : Point 2}
    {P : ι → Prop} (hP : ∀ᶠ i in l, P i)
    {y : ι → X} {x : X} (hy : Tendsto y l (𝓝 x))
    (hk : TendstoLocallyUniformlyOn (fun i => (H i).kernel) K l (offSites z)) :
    ∃ j : ℕ → ι, (∀ n, P (j n)) ∧ Tendsto (y ∘ j) atTop (𝓝 x) ∧
      ∀ q ∈ offSites z, Tendsto (fun n => (H (j n)).kernel q) atTop (𝓝 (K q)) := by
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let s (n : ℕ) := Metric.closedBall (0 : Point 2) n ∩
    ({q : Point 2 | r n ≤ dist q 0} ∩ {q : Point 2 | r n ≤ dist q z})
  have hs (n : ℕ) : IsCompact (s n) :=
    (isCompact_closedBall _ _).inter_right
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le continuous_const (continuous_id.dist continuous_const)))
  have hu (n : ℕ) : s n ⊆ offSites z := fun _ hq =>
    ⟨dist_pos.mp ((hr n).trans_le hq.2.1), dist_pos.mp ((hr n).trans_le hq.2.2)⟩
  have h (n : ℕ) : ∃ i, P i ∧ dist (y i) x < r n ∧
      ∀ q ∈ s n, dist (K q) ((H i).kernel q) < r n := by
    have hm := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hs n)).mp
      (hk.mono (hu n))
    exact (hP.and ((Metric.tendsto_nhds.mp hy _ (hr n)).and
      (Metric.tendstoUniformlyOn_iff.mp hm _ (hr n)))).exists
  choose j hj h₁ h₂ using h
  refine ⟨j, hj, Metric.tendsto_nhds.mpr fun ε hε => ?_, ?_⟩
  · filter_upwards [ht.eventually_lt_const hε] with n hn
    exact (h₁ n).trans hn
  intro q hq
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const hε, ht.eventually_le_const (dist_pos.mpr hq.1),
    ht.eventually_le_const (dist_pos.mpr hq.2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (dist q 0)] with n hn h₃ h₄ h₅
  rw [dist_comm]
  exact (h₂ n q ⟨h₅, h₃, h₄⟩).trans hn

theorem Chart.Regular.test_integrable {H : Chart} (h : H.Regular)
    {b : Point 2 → ℝ} (hb : Continuous b) :
    Integrable (fun q => b q * H.kernel q) := by
  have hi := (pair_distribution h.law h.width h.scalar h.window h.compact h.length
    (H.test_continuous hb) H.u H.v H.z).1
  have hc := (hi.comp_smul h.positive.ne').const_mul (H.factor * H.scale ^ 3)
  refine hc.congr (.of_forall fun q => ?_)
  simp only [Chart.test, inv_smul_smul₀ h.positive.ne', Chart.kernel, mul_left_comm]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
