module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Push

/-! A limit valid for every converging choice of the two parameters
is locally uniform along the same physical ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Set
open scoped Topology

def domain : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioi 0

def Moving (u : Ultrafilter ℕ) (q : ℕ → ℝ → ℝ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ z ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] z) →
    Tendsto (fun i => q i (y i).1 (y i).2) u (𝓝 (g z.2))

variable {u : Ultrafilter ℕ} {q : ℕ → ℝ → ℝ → ℝ} {g : ℝ → ℝ}

private theorem close (h : Moving u q g) (hu : (u : Filter ℕ) ≤ atTop)
    {ε : ℝ} (he : 0 < ε) {z : ℝ × ℝ} (hz : z ∈ domain) :
    ∃ δ > 0, ∀ᶠ i in u, ∀ y ∈ domain, dist y z < δ → dist (q i y.1 y.2) (g z.2) < ε := by
  classical
  by_contra hn
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let bad (i n : ℕ) := ∃ y ∈ domain, dist y z < r n ∧ ε ≤ dist (q i y.1 y.2) (g z.2)
  have hb (n : ℕ) : ∀ᶠ i in u, bad i n := by
    have hn' : ¬∀ᶠ i in u, ∀ y ∈ domain, dist y z < r n →
        dist (q i y.1 y.2) (g z.2) < ε := fun hh => hn ⟨_, hr n, hh⟩
    filter_upwards [(not_eventually.mp hn').eventually] with i hi
    push Not at hi
    exact hi
  let k i := Nat.findGreatest (bad i) i
  have hk : Tendsto k u atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(eventually_ge_atTop n).filter_mono hu, hb n] with i hi hi'
    exact Nat.le_findGreatest hi hi'
  let y i := if hf : bad i (k i) then hf.choose else z
  have hy : ∀ᶠ i in u, y i ∈ domain ∧ dist (y i) z < r (k i) ∧
      ε ≤ dist (q i (y i).1 (y i).2) (g z.2) := by
    filter_upwards [hb 0] with i hi
    have hf : bad i (k i) := Nat.findGreatest_spec (Nat.zero_le i) hi
    rw [show y i = hf.choose from dite_eq_left hf]
    exact hf.choose_spec
  have hy' : Tendsto y u (𝓝[domain] z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_, hy.mono (fun _ hi => hi.1)⟩
    intro δ hδ
    filter_upwards [hy, (ht.comp hk).eventually_lt_const hδ] with i hi hi'
    exact hi.2.1.trans hi'
  obtain ⟨i, hi, hi'⟩ := (hy.and (Metric.tendsto_nhds.mp (h _ hz _ hy') _ he)).exists
  exact hi.2.2.not_gt hi'

theorem Moving.uniform (h : Moving u q g) (hu : (u : Filter ℕ) ≤ atTop) :
    TendstoLocallyUniformlyOn (fun i z => q i z.1 z.2) (fun z => g z.2) u domain := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr fun ε he z hz => ?_
  obtain ⟨δ, hd, hb⟩ := close h hu (half_pos he) hz
  refine ⟨domain ∩ Metric.ball z δ, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hd)), ?_⟩
  filter_upwards [hb] with i hi y hy
  have hm : Tendsto (fun _ : ℕ => y) u (𝓝[domain] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds, Eventually.of_forall fun _ => hy.1⟩
  have hle : dist (g y.2) (g z.2) ≤ ε / 2 :=
    le_of_tendsto ((h y hy.1 _ hm).dist tendsto_const_nhds)
      (hb.mono fun _ hh => (hh y hy.1 hy.2).le)
  have hlt := hi y hy.1 hy.2
  rw [dist_comm] at hlt
  exact (dist_triangle _ (g z.2) _).trans_lt
    ((add_lt_add_of_le_of_lt hle hlt).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
end
