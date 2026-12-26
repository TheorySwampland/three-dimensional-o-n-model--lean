module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip.Error
import Mathlib.Tactic

/-! One signed integration by parts with the single-coordinate cutoff. The
exponential error is independent of the number of time steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology

open Finset
variable {ι : Type} {m : ℕ} {Δ b K L A : ℝ}

variable {rev : Bool} {j : Fin m} {i : ι}
  {G M : Column m → ℝ} {H : State Unit → ℝ}

theorem Slice.integrable_count (a : Slice rev j K L A G M H) (hK : 0 < K) (Δ : ℝ) :
    Integrable (fun w => M w * (χ K w () * G w)) (law m Unit Δ) := by
  obtain ⟨B,C,hB,hC,hg,hc⟩ := a.bounds hK
  exact hg.integrable_product hc hK hB hC a.measG a.measM Δ

theorem Slice.integrable_score (a : Slice rev j K L A G M H) (hK : 0 < K) (Δ : ℝ) :
    Integrable (fun w => |H (X w (Innovation.node rev j))| * (χ K w () * G w))
      (law m Unit Δ) := by
  obtain ⟨B,C,hB,hC,hg,hc⟩ := a.bounds hK
  have hi := hg.integrable hK hB a.measG Δ
  have hm : Measurable (fun w : Column m => |clamp C H (X w (Innovation.node rev j))|) :=
    continuous_abs.measurable.comp ((measurable_clamp C a.measH).comp (continuous_X _).measurable)
  have h := hi.bdd_mul (c := C) hm.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_eq_abs,abs_abs]
    exact abs_clamp hC _ _)
  simpa only [(a.clamp_mul hK hc _).2] using h

theorem Slice.integrable_innovation (a : Slice rev j K L A G M H)
    (hΔ : 0 < Δ) (hK : 0 < K) :
    Integrable (fun w => H (X w (Innovation.node rev j)) * (χ K w () * G w) *
      innovation rev j w ()) (law m Unit Δ) := by
  obtain ⟨B,C,hB,hC,hg,hc⟩ := a.bounds hK
  have hu := Innovation.bound hΔ ((continuous_χ K ()).measurable.mul a.measG)
    (fun w => (hg.density hK hB w).1) (hg.integrable hK hB a.measG Δ)
    ((integrable_F m Δ K ()).const_mul B) (a.control hK hB hg)
    (measurable_clamp C a.measH) (abs_clamp hC _)
  simpa only [Pi.mul_apply,(a.clamp_mul hK hc _).1] using hu.1

theorem Slice.bound
    (a : Slice rev j K L A G M H)
    (hΔ : 0 < Δ) (hb : 0 < b) (hm : (m:ℝ)*Δ ≤ b) (hK : 0 < K) (hA : 0 ≤ A)
    (hκ : 1/2 ≤ κ m Δ K) :
    let D := fun w => χ K w () * G w
    |∫ w, H (X w (Innovation.node rev j)) * D w * innovation rev j w () ∂law m Unit Δ| ≤
      Δ * (L * (∫ w, |H (X w (Innovation.node rev j))| * D w ∂law m Unit Δ) +
        (16*A*Real.exp (-(K^2/(32*b)))/K) * ∫ w, M w * D w ∂law m Unit Δ) := by
  obtain ⟨B,C,hB,hC,hg,hc⟩ := a.bounds hK
  have hu := Innovation.bound hΔ ((continuous_χ K ()).measurable.mul a.measG)
    (fun w => (hg.density hK hB w).1) (hg.integrable hK hB a.measG Δ)
    ((integrable_F m Δ K ()).const_mul B) (a.control hK hB hg)
    (measurable_clamp C a.measH) (abs_clamp hC _)
  have h := hu.2.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (a.error hΔ hb hm hK hA hκ hB hC hg hc)) hΔ.le)
  simpa only [Pi.mul_apply,(a.clamp_mul hK hc _).1,(a.clamp_mul hK hc _).2] using h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Clip
end
