module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mirror

/-! A bound on each conditional mean implies the same bound after
averaging the exterior spins. The conditional density is allowed a
constant factor depending on the exterior. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Slice

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (mean_const mean_sub)
open QuantumFieldTheory.SpinField.Critical (integral_nonneg_of_overwrite)

variable {N : ℕ+} {I T : Type} [Fintype I] [Fintype T] {u : ℝ}

private theorem centered {G F : (I → Spin N) → ℝ} (hG : Continuous G) (hF : Continuous F) :
    mean G F ≤ u ↔ 0 ≤ ∫ η, (u - F η) * Real.exp (G η) ∂spinProduct N I := by
  have he : mean G (fun η => u - F η) = u - mean G F := by
    rw [mean_sub G continuous_const hF hG, mean_const hG]
  rw [← sub_nonneg, ← he, mean, le_div_iff₀ (LeeYang.partition_pos hG), zero_mul]

theorem resample (e : I ↪ T) {H : (T → Spin N) → ℝ} {F : (I → Spin N) → ℝ}
    (hH : Continuous H) (hF : Continuous F)
    (hc : ∀ σ, ∃ (G : (I → Spin N) → ℝ) (c : ℝ), Continuous G ∧ 0 ≤ c ∧
      (∀ η, Real.exp (H (overwrite e σ η)) = Real.exp (G η) * c) ∧ mean G F ≤ u) :
    mean H (fun σ => F (σ ∘ e)) ≤ u := by
  have h : Continuous fun σ : T → Spin N => F (σ ∘ e) :=
    hF.comp (continuous_pi fun _ => continuous_apply _)
  rw [centered hH h]
  apply integral_nonneg_of_overwrite e
  · exact ((continuous_const.sub h).mul hH.rexp).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  intro σ
  obtain ⟨G,c,hG,hn,he,hu⟩ := hc σ
  have ha (η : I → Spin N) : overwrite e σ η ∘ e = η := funext (overwrite_at _ _ _)
  simp only [ha, he, ← mul_assoc, integral_mul_const]
  exact mul_nonneg ((centered hG hF).mp hu) hn

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Slice
