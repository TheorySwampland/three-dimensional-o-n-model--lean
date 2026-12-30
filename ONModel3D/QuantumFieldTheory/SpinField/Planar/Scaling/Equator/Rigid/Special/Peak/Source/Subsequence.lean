module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Moving
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Choose

/-! Select the lattice step once for all positive curvatures and
all times in the unit step. The same indices keep the mirror bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Filter Set
open scoped Topology

theorem Moving.extract {u : Ultrafilter ℕ} {q : ℕ → ℝ → ℝ → ℝ}
    {g : ℝ → ℝ} {a m : ℕ → ℝ} {B : ℝ}
    (h : Moving u q g) (hu : (u : Filter ℕ) ≤ atTop) (ha : ∀ i, 0 < a i)
    (hb : ∀ ε > 0, ∀ᶠ i in u, m i ≤ (B + ε) * a i) :
    ∃ k : ℕ → ℕ, StrictMono k ∧
      (∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0, Tendsto (fun i => q (k i) t s) atTop (𝓝 (g s))) ∧
      ∀ ε > 0, ∀ᶠ i in atTop, m (k i) ≤ (B + ε) * a (k i) := by
  obtain ⟨δ, _, hδ, hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let K (n : ℕ) := Icc (δ n) 1 ×ˢ Icc (δ n) (n : ℝ)
  have hsub (n : ℕ) : K n ⊆ domain := fun _ hz =>
    ⟨⟨(hδ n).trans_le hz.1.1, hz.1.2⟩, (hδ n).trans_le hz.2.1⟩
  have hK (n) : IsCompact (K n) := isCompact_Icc.prod isCompact_Icc
  have hn (n) : ∃ i : ℕ, n ≤ i ∧ m i ≤ (B + δ n) * a i ∧
      ∀ z ∈ K n, dist (g z.2) (q i z.1 z.2) < δ n := by
    have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hK n)).mp
      ((h.uniform hu).mono (hsub n))
    exact (((eventually_ge_atTop n).filter_mono hu).and
      ((hb _ (hδ n)).and (Metric.tendstoUniformlyOn_iff.mp ht _ (hδ n)))).exists
  choose j hj h₁ h₂ using hn
  obtain ⟨k, hk, hjk⟩ := strictMono_subseq_of_id_le hj
  have hv := hd.comp hk.tendsto_atTop
  refine ⟨j ∘ k, hjk, ?_, ?_⟩
  · intro t ht s hs
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [hv.eventually_le_const ht.1, hv.eventually_le_const hs,
      (tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop).eventually_ge_atTop s,
      hv.eventually_lt_const he] with i ht' hs' hn' hi
    rw [dist_comm]
    exact (h₂ (k i) (t, s) ⟨⟨ht', ht.2⟩, hs', hn'⟩).trans hi
  · intro ε he
    filter_upwards [hv.eventually_le_const he] with i hi
    exact (h₁ (k i)).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hi) (ha _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
