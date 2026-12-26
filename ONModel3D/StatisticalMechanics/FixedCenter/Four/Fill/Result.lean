module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Transport
import Mathlib.Tactic

/-! Reference cost of the marked-edge replacement, centerstep/stream.md,
(6). The same bound works on the entire time mesh, with constants
independent of the mesh size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}
variable [Fintype V] [Fintype E]

theorem bound (hd : Degree G) (hK : 1 ≤ K) (I : Finset E)
    {F : Base N V E → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x in {x | Keep K I x}, ∫⁻ y, F (replace G I x y) ∂fill G K I ∂G.pool) ≤
      ENNReal.ofReal (Real.exp (cost G.β * (1 + K) * I.card)) * ∫⁻ x, F x ∂G.pool := by
  have := fill_probability G (zero_lt_one.trans_le hK) I
  exact transport (replace_preserving G I) (measurableSet_keep K I)
    (continuous_density G).measurable ((measurable_weight G.β K I).comp measurable_snd)
    (continuous_spare G I).measurable (fun x => (density_pos G x).le)
    (pool_eq G) rfl (spare_unit G I) (Real.exp_pos _).le (compare_base hd hK I) hf

omit [DecidableEq V] [DecidableEq E] in
theorem spare_world (G : Graph N V E) (m : ℕ) (Δ : ℝ) (I : Finset E) :
    (∫⁻ x, ENNReal.ofReal (spare G I x.1) ∂freshWorld G m Δ) = 1 :=
  (measurePreserving_fst.lintegral_comp
    (continuous_spare G I).measurable.ennreal_ofReal).trans (spare_unit G I)

theorem bound_world (hd : Degree G) (hK : 1 ≤ K)
    (hκ : 1/2 ≤ Clip.κ m Δ R) (I : Finset E)
    {F : World N V E m → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x in {x | Keep K I x.1}, ∫⁻ y, F (replaceWorld G I x y)
        ∂refill G m Δ K R I ∂G.law m Δ) ≤
      ENNReal.ofReal (Real.exp (cost G.β * (1 + K) * I.card)) * ∫⁻ x, F x ∂G.law m Δ := by
  have := refill_probability G (zero_lt_one.trans_le hK)
    (lt_of_lt_of_le (by norm_num) hκ) I
  exact transport (replaceWorld_preserving G m Δ I)
    ((measurableSet_keep K I).preimage measurable_fst)
    ((continuous_density G).measurable.comp measurable_fst)
    (measurable_worldWeight G m Δ K R I)
    ((continuous_spare G I).measurable.comp measurable_fst)
    (fun x => (density_pos G x.1).le) (law_eq G m Δ) rfl (spare_world G m Δ I)
    (Real.exp_pos _).le (compare_world hd hK hκ I) hf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
