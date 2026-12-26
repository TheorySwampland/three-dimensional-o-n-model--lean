module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Count
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Radial
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Tail

/-! Second moment of the pre-replacement reading under the full tilt,
uniform in the graph size and the chosen time node. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ β B K : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

variable [DecidableEq V] [DecidableEq E]

theorem continuous_old (hs : 0 < s) : Continuous (Damage.old G t i s) := by
  have hc := Terminal.continuous_count G t i hs
  have hr := (continuous_apply i).comp (Terminal.continuous_radius G s)
  exact ((continuous_const.add (hc.pow 2)).add
    (((continuous_apply (i.1,true)).comp continuous_fst.snd).norm.pow 2)).add (hr.pow 2)

theorem old_sq_le (a r T : ℝ) :
    (1+a^2+r^2+T^2)^2 ≤ 4*(1+a^4+r^4+T^4) := by
  nlinarith only [sq_nonneg (1-a^2), sq_nonneg (1-r^2), sq_nonneg (1-T^2),
    sq_nonneg (a^2-r^2), sq_nonneg (a^2-T^2), sq_nonneg (r^2-T^2)]

theorem bound (h : Radial.Control G t m Δ i.1)
    (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β) (j : Fin m) :
    Integrable (fun ω => Damage.old G t i (Polar.time Δ j) (now ω (j.val+1)) ^ 2)
      (Tilted.law G t m Δ) ∧
    (∫ ω, Damage.old G t i (Polar.time Δ j) (now ω (j.val+1)) ^ 2 ∂Tilted.law G t m Δ) ≤ D G.β := by
  let := Tilted.probability G h.ht h.size h.short
  obtain ⟨ha, ea⟩ := count G t i h hm j
  obtain ⟨hr, er⟩ := center G t i h hm
  obtain ⟨ht, et⟩ := leaf G t i h hm j
  have hs := Convert.time_pos h.size j
  have hc := (continuous_old G t i hs).comp (Convert.continuous_now m (j.val+1))
  have h₁ := (integrable_const (1:ℝ)).fun_add ha
  have h₂ := h₁.fun_add hr
  refine Buffer.comparison (hc.pow 2).measurable (fun _ => sq_nonneg _)
    (fun ω => old_sq_le (Terminal.count G t i (Polar.time Δ j) (now ω (j.val+1)))
      ‖ω.1.2 (i.1,true)‖ (G.T ω.1 (Polar.time Δ j) (Mesh.X ω.2 (j.val+1)) true i))
    ((h₂.fun_add ht).const_mul 4) ?_
  rw [integral_const_mul, integral_add h₂ ht, integral_add h₁ hr, integral_add
    (integrable_const _) ha, integral_const, probReal_univ, one_smul, D]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add le_rfl ea) er) et)
    (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old
end
