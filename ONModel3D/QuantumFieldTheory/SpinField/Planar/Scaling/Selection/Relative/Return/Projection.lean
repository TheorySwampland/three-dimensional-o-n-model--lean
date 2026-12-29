module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Avoid

/-! Transfer a two-term estimate to bridges that avoid a fixed
exterior set. Both terms on the right remain positive readings on
the original bridge, with identical avoidance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open MeasureTheory Filter
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge NonGaussian.Bridge.Chain
open Equator.Window.Bridge.Transit (Projection tilt)
open Record.Contact (around)
open scoped ENNReal Classical Topology

variable {Λ : Finset Site}
local notation "G" => freeGraph betaChi_pos.le Λ

theorem sample_univ {q : ↥Λ → ℝ} (hq : 0 ≤ q) (a b : ↥Λ) :
    sample q a b Set.univ = ENNReal.ofReal (response G q a b) := by
  simp only [sample,tested,Set.mem_univ,ite_true,one_mul,ordinary_total G hq]

private theorem act_linear (e C : ℝ≥0∞) (k l : Kernel ↥Λ) (F : Reading ↥Λ) (q : ↥Λ → ℝ) :
    act (fun w => e*k w + C*l w) F q = e * act k F q + C * act l F q := by
  simp only [act,add_mul,mul_assoc,tsum_add,ENNReal.tsum_mul_left]

theorem protect {L : ℕ} (p : Projection L) (i : ℕ) (c : Site) (a b : ↥Λ)
    (E F : Set (Finset ↥Λ)) (S : Finset ↥Λ)
    (hs : ∀ x ∈ S, x.val ∉ around c (L*2^i)) (η K : ℝ)
    (he : ∀ q : ↥Λ → ℝ, 0 ≤ q → q ≤ 1 →
      (∀ x : ↥Λ, x.val ∈ around c (10*2^i) → q x = 1) →
      sample q a b E ≤ ENNReal.ofReal η * ENNReal.ofReal (response G q a b) +
        ENNReal.ofReal K * sample q a b F) :
    sample 1 a b (E ∩ avoid S) ≤
      4 * (ENNReal.ofReal η * sample 1 a b (avoid S) +
        ENNReal.ofReal K * sample 1 a b (F ∩ avoid S)) := by
  let e := ENNReal.ofReal η
  let C := ENNReal.ofReal K
  let k : Kernel ↥Λ := fun w => e * probe a b Set.univ w + C * probe a b F w
  have h (n : ℕ) : act (probe a b E) (Z G * tilt (dose S n)) 1 ≤
      4 * (e * act (probe a b Set.univ) (Z G * tilt (dose S n)) 1 +
        C * act (probe a b F) (Z G * tilt (dose S n)) 1) := by
    rw [← act_linear,← mul_one (4:ℝ≥0∞)]
    refine p.tilted i c _ (dose_nonneg S n) ?_ _ k 1 ?_
    · intro x hx
      exact ite_eq_right fun hi => hs x hi hx
    intro q hq hu hi
    rw [one_mul,act_linear,probe_act,probe_act,probe_act,sample_univ hq,
      mul_left_comm e,mul_left_comm C,← mul_add]
    exact mul_le_mul_right (he q hq hu hi) _
  have h₁ := ((ENNReal.continuous_const_mul (show e ≠ ⊤ from ENNReal.ofReal_ne_top)).tendsto
    _).comp (probe_limit a b Set.univ S)
  have h₂ := ((ENNReal.continuous_const_mul (show C ≠ ⊤ from ENNReal.ofReal_ne_top)).tendsto
    _).comp (probe_limit a b F S)
  have h₃ := ((ENNReal.continuous_const_mul (show (4:ℝ≥0∞) ≠ ⊤ by norm_num)).tendsto
    _).comp (h₁.add h₂)
  have hl := le_of_tendsto_of_tendsto (probe_limit a b E S) h₃ (Eventually.of_forall h)
  rw [Set.univ_inter,mul_left_comm e,mul_left_comm C,← mul_add,mul_left_comm 4] at hl
  exact (ENNReal.mul_le_mul_iff_right (Z_pos G 1).ne' (Z_top G 1)).mp hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
