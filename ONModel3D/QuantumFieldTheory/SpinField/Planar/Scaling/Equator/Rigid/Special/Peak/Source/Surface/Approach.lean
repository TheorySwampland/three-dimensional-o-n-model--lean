module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Compact
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Push

/-! To pass a secant bound through a lattice limit, approximate
one fixed point at a time and choose the point approaching the
centre slowly enough. No countable base for the ultrafilter
is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter Set
open scoped Topology

variable {X : Type*} [MetricSpace X] {u : Ultrafilter ℕ} {K : Set X}
    {x : X} {f : ℕ → X → ℝ} {g : X → ℝ} {c : ℝ}

theorem approach (hu : (u : Filter ℕ) ≤ atTop)
    (hf : ∀ y ∈ K, Tendsto (fun i => f i y) u (𝓝 (g y)))
    (hh : ∀ s : ℕ → X, Tendsto s u (𝓝[K] x) → Tendsto (fun i => f i (s i)) u (𝓝 c)) :
    Tendsto g (𝓝[K] x) (𝓝 c) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  by_contra hn
  obtain ⟨r,_,hr,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hb (n : ℕ) : ∃ y ∈ K, dist y x < r n ∧ ε ≤ dist (g y) c := by
    obtain ⟨y,hy,hy',he'⟩ := ((not_eventually.mp hn).and_eventually
      (show ∀ᶠ y in 𝓝[K] x, y ∈ K ∧ dist y x < r n from
        inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (hr n))))).exists
    exact ⟨y,hy',he',le_of_not_gt hy⟩
  choose y hy hd hy' using hb
  let good (i n : ℕ) := dist (f i (y n)) (g (y n)) < ε/2
  have hg (n) : ∀ᶠ i in u, good i n := Metric.tendsto_nhds.mp (hf _ (hy n)) _ (half_pos he)
  let k i := Nat.findGreatest (good i) i
  have hk : Tendsto k u atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(eventually_ge_atTop n).filter_mono hu,hg n] with i hi hi'
    exact Nat.le_findGreatest hi hi'
  have hs : Tendsto (fun i => y (k i)) u (𝓝[K] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun δ hδ => ?_,
      Eventually.of_forall fun i => hy _⟩
    exact ((ht.comp hk).eventually_lt_const hδ).mono fun i hi => (hd _).trans hi
  obtain ⟨i,hi,hj⟩ := ((hg 0).and (Metric.tendsto_nhds.mp (hh _ hs) _ (half_pos he))).exists
  have h₁ : good i (k i) := Nat.findGreatest_spec (Nat.zero_le i) hi
  exact (hy' (k i)).not_gt ((dist_triangle _ (f i (y (k i))) _).trans_lt
    ((add_lt_add ((dist_comm ..).trans_lt h₁) hj).trans_eq (add_halves ε)))

theorem internal (hu : (u : Filter ℕ) ≤ atTop)
    (hh : ∀ s : ℕ → X, Tendsto s u (𝓝[K] x) → Tendsto (fun i => g (s i)) u (𝓝 c)) :
    Tendsto g (𝓝[K] x) (𝓝 c) :=
  approach (f := fun _ => g) hu (fun _ _ => tendsto_const_nhds) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
