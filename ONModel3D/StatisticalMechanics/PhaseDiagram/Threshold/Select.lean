module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Definition
import Mathlib.Topology.Sequences

/-! Select diverging sides and susceptibilities at parameters approaching
any point of the closure. See continuity/endpoint.md, lines 32–55,
and continuity/boundary.md, lines 27–29. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter
open scoped Topology

theorem chi_volume (N : ℕ+) (β : ℝ) (L : Side) : chi N β L ≤ (L.val : ℝ)^3 := by
  unfold chi whole
  calc
    _ ≤ ∑ _y : Cube L, (1 : ℝ) := by
      refine Finset.sum_le_sum fun y _ => ?_
      obtain ⟨x, rfl⟩ := project_surjective L y
      rw [← pair_eq]
      exact (le_abs_self _).trans (abs_spinTwoPoint_le_one _ _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
      simp only [Cube, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow]

theorem exists_large {N : ℕ+} {β : ℝ} (h : β ∈ unbounded N) (k : ℕ) :
    ∃ L : Side, k ≤ L.val ∧ (k : ℝ) < chi N β L := by
  obtain ⟨_, ⟨L, rfl⟩, hL⟩ := not_bddAbove_iff.mp h.2 (max (k : ℝ) ((k : ℝ)^3))
  obtain ⟨hk,hk₃⟩ := max_lt_iff.mp hL
  refine ⟨L, ?_, hk⟩
  by_contra! hsmall
  have hpow : (L.val : ℝ)^3 ≤ (k : ℝ)^3 := by
    exact_mod_cast Nat.pow_le_pow_left hsmall.le 3
  exact hk₃.not_ge ((chi_volume N β L).trans hpow)

theorem unbounded_sequence {N : ℕ+} {β : ℝ} (h : β ∈ closure (unbounded N)) :
    ∃ (b : ℕ → ℝ) (a : ℕ → Side), Tendsto b atTop (𝓝 β) ∧
      Tendsto (fun i => (a i).val) atTop atTop ∧
      Tendsto (fun i => chi N (b i) (a i)) atTop atTop := by
  obtain ⟨b, hb, ht⟩ := mem_closure_iff_seq_limit.mp h
  choose a ha hχ using fun i => exists_large (hb i) i
  exact ⟨b, a, ht, tendsto_atTop_mono ha tendsto_id,
    tendsto_atTop_mono (fun i => (hχ i).le) tendsto_natCast_atTop_atTop⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
