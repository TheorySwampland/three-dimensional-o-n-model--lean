module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Final.Shift

/-! Domination of the doubled local shift by the shift used in
the height limit, with the axis pair changed by symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Final

open Filter MeasureTheory LeeYang PhaseDiagram
open Four.Stream (Graph)
open Large (prismMap uniform side torusGain)
open Moderate.Coupling (Distinct)
open Five.Closure (p slack scale)
open Five.Exchange (Cost)
open scoped Topology

variable {N : ℕ+} {a b c d i j : Fin N} {β t Δ : ℝ} {m n M l : ℕ}

variable {V E : Type} [Fintype V] [Fintype E]

theorem gain_mul (G : Graph N V E) (u : E → ℝ) {r : ℝ} (hr : 1 ≤ r) :
    Tilted.gain G u ≤ Tilted.gain G (fun e => r * u e) := by
  rw [← Tilted.log_mass, ← Tilted.log_mass]
  refine Real.log_le_log (Tilted.mass_pos _ _)
    (LayerBridge.Capacity.mean_mono G.continuous_H (Tilted.continuous_original _ _)
      (Tilted.continuous_original _ _) fun σ => ?_)
  rw [Tilted.original, Tilted.original, Moderate.Exchange.localRatio_eq G.axes.ab,
    Moderate.Exchange.localRatio_eq G.axes.ab]
  exact ratio_le G.u G.v (fun _ => G.pos.le) u (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) hr

theorem gain_double (G : Graph N V E) (u : E → ℝ) :
    Tilted.gain G u ≤ Tilted.gain G (fun e => 2 * u e) :=
  gain_mul G u one_le_two

theorem gain_le [NeZero n] [NeZero M] (hβ : 0 < β) (hd : Distinct a b c d) (hij : i ≠ j)
    (l : ℕ) (t : ℝ) :
    Tilted.gain (Prism.graph hβ hd n M) (fun e => 2 * (2^l * (t * uniform e))) ≤
      torusGain β (prismMap n M) i j (fun e => scale l t * uniform e) := by
  refine (gain_mul _ _ Five.Closure.p_gt.le).trans_eq ?_
  rw [Prism.gain_eq hβ hd hij]
  exact congrArg _ (funext fun e => by unfold scale; ring)

theorem bounds [NeZero n] [NeZero M] (hβ : 0 < β) (hd : Distinct a b c d) (hij : i ≠ j)
    (l : ℕ) (t : ℝ) :
    let G := Prism.graph hβ hd n M
    let u := fun e : Prism.Edge n M => 2^l * (t * uniform e)
    0 ≤ Tilted.gain G u ∧ Tilted.gain G u ≤ Tilted.gain G (fun e => 2 * u e) ∧
      Tilted.gain G (fun e => 2 * u e) ≤
        torusGain β (prismMap n M) i j (fun e => scale l t * uniform e) :=
  ⟨Tilted.gain_nonneg _ _, gain_double _ _, gain_le hβ hd hij l t⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Final
end
