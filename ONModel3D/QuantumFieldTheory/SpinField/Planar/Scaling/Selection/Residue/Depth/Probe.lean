module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth.Word
public import Mathlib.Analysis.Analytic.Composition
import Mathlib.Tactic.Positivity

/-! A fixed number of legs per word allows infinitely many positions
and phases. Joint convergence on the product with the top filter gives
the uniform estimates needed to return to the table norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth

open Filter PowerSeries
open scoped Topology

variable {σ Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter σ} {P : Ω → E →L[ℝ] ℝ} {m : ℕ}
  {u : σ → FormalMultilinearSeries ℝ ℝ E} {v : FormalMultilinearSeries ℝ ℝ E}

structure Norming (P : Ω → E →L[ℝ] ℝ) (C : ℝ) : Prop where
  positive : 0 < C
  bounded : ∀ i, ‖P i‖ ≤ C
  detect : ∀ x : E, ∀ d > (0:ℝ), (∀ i, ‖P i x‖ ≤ d) → ‖x‖ ≤ C * d

def signal (P : Ω → E →L[ℝ] ℝ) (v : FormalMultilinearSeries ℝ ℝ E) (i : Ω) :
    PowerSeries ℝ := PowerSeries.mk fun k => P i (v.coeff k)

variable {C : ℝ}

theorem Norming.bounded_target (h : Norming P C) (v : FormalMultilinearSeries ℝ ℝ E) (m : ℕ) :
    Bounded (l ×ˢ (⊤ : Filter Ω)) m (fun z => signal P v z.2) := by
  intro i _
  refine ⟨C * ‖v.coeff i‖, eventually_map.mpr (Eventually.of_forall fun z => ?_)⟩
  change ‖coeff i (signal P v z.2)‖ ≤ C * ‖v.coeff i‖
  rw [signal, coeff_mk]
  exact (P z.2).le_of_opNorm_le (h.bounded _) _

theorem Norming.transfer (h : Norming P C)
    (hc : Matches (l ×ˢ (⊤ : Filter Ω)) m (fun z => signal P (u z.1) z.2)
      (fun z => signal P v z.2)) (k : ℕ) (hk : k ≤ m) :
    Tendsto (fun s => (u s).coeff k) l (𝓝 (v.coeff k)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := ε / 2 / C
  have hd := div_pos (half_pos hε) h.positive
  obtain ⟨S, hs, T, ht, he⟩ := eventually_prod_iff.mp
    ((hc k hk).norm.eventually_le_const (by simpa only [norm_zero] using hd))
  filter_upwards [hs] with s h₁
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (h.detect _ d hd ?_) ?_
  · intro i
    have h₂ := he h₁ (eventually_top.mp ht i)
    simpa only [signal, coeff_mk, map_sub] using h₂
  rw [show C * d = ε / 2 from mul_div_cancel₀ _ h.positive.ne']
  exact half_lt_self hε

theorem Norming.word {I : Type*} [Fintype I] (h : Norming P C)
    {leg : I → σ × Ω → PowerSeries ℝ}
    (hp : ∀ i, ∀ᶠ z in l ×ˢ ⊤, 0 ≤ coeff 0 (leg i z))
    (hs : ∀ i, UnitLimit (l ×ˢ ⊤) m (fun z => leg i z ^ 2))
    (hn : Matches (l ×ˢ (⊤ : Filter Ω)) m
      (fun z => (∏ i, leg i z) * signal P (u z.1) z.2) (fun z => signal P v z.2)) :
    ∀ k ≤ m, Tendsto (fun s => (u s).coeff k) l (𝓝 (v.coeff k)) :=
  h.transfer (normalized hp hs hn (h.bounded_target v m))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Depth
end
