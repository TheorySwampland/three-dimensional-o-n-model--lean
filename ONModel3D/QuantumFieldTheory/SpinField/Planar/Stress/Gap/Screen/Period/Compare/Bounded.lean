module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Total variation on a common lattice patch -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare

open Construction Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s N : ℕ} {C ε : ℝ}
    {X Y F : Observable} {x y : Site}

/-- Extend the estimate from continuous functions to arbitrary bounded Borel tests
without changing either the observed set or the bound. -/
theorem bounded_of_continuous {V : Type} [Fintype V] {φ : Site → V}
    {W : (V → Circle) → ℝ} {S : Set Site} {B D : ℝ} (hW : Continuous W)
    (hc : ∀ G : Observable, Continuous G → DependsOn G S → (∀ σ, |G σ| ≤ B) →
      |Twist.average W (Local.read φ G) - ∫ σ, G σ ∂ν.toMeasure| ≤ D)
    (hf : Measurable F) (hl : DependsOn F S) (hb : ∀ σ, |F σ| ≤ B) :
    |Twist.average W (Local.read φ F) - ∫ σ, F σ ∂ν.toMeasure| ≤ D := by
  let ψ := fun z : V → Circle => fun x : Site => XY.point.symm (z (φ x))
  have hm : Continuous ψ := continuous_pi fun x =>
    XY.point.symm.continuous.comp (continuous_apply (φ x))
  let μ : ProbabilityMeasure (SpinConfiguration 2) := ⟨(XY.product V).map ψ,
    (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance⟩
  obtain ⟨_,g,hg,hd,_,hμ,hν⟩ := WallGate.approx μ ν (F := F) ⟨hf,B,hb⟩ hl
  have hp : 0 ≤ B := (abs_nonneg _).trans (hb (exterior 0))
  let q := fun a : ℝ => max (-B) (min a B)
  have hq : Continuous q := by unfold q; fun_prop
  have he (σ) : q (F σ) = F σ := by
    obtain ⟨hl',hu⟩ := abs_le.mp (hb σ)
    exact (congrArg (max (-B)) (min_eq_left hu)).trans (max_eq_right hl')
  let G : ℕ → Observable := fun k => q ∘ g k
  have hG (k) : Continuous (G k) := hq.comp (hg k)
  have hD (k) : DependsOn (G k) S := fun _ _ h => congrArg q (hd k h)
  have hB (k σ) : |G k σ| ≤ B :=
    abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hp) (min_le_right _ _)⟩
  have hlν : Tendsto (fun k => ∫ σ, G k σ ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, F σ ∂ν.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun k => (hG k).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun k => Eventually.of_forall fun σ => by
        rw [Real.norm_eq_abs]
        exact hB k σ
    · filter_upwards [hν] with σ h
      rw [← he σ]
      exact (hq.tendsto _).comp h
  have hlμ : Tendsto (fun k => Twist.average W (Local.read φ (G k))) atTop
      (𝓝 (Twist.average W (Local.read φ F))) := by
    unfold Twist.average
    apply Tendsto.div_const
    refine tendsto_integral_of_dominated_convergence (fun z => B * ‖W z‖)
      (fun k => ((Local.continuous_read φ (hG k)).mul hW).aestronglyMeasurable)
      ((hW.norm.integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul B) ?_ ?_
    · intro k
      exact Eventually.of_forall fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by rw [Real.norm_eq_abs]; exact hB k (ψ z))
          (norm_nonneg _)
    · have ha : ∀ᵐ z ∂XY.product V, Tendsto (fun k => g k (ψ z)) atTop (𝓝 (F (ψ z))) :=
        ae_of_ae_map hm.measurable.aemeasurable hμ
      filter_upwards [ha] with z h
      have hw : Tendsto (fun k => G k (ψ z)) atTop (𝓝 (F (ψ z))) := by
        rw [← he (ψ z)]
        exact (hq.tendsto _).comp h
      exact hw.mul_const _
  exact le_of_tendsto (hlμ.sub hlν).abs (Eventually.of_forall fun k =>
    hc (G k) (hG k) (hD k) (hB k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare
end
