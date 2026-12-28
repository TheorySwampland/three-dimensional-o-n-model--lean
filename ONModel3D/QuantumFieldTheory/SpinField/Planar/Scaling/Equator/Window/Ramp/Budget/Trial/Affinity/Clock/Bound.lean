module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock.Cell

/-! The two-end stopping estimate at a fixed number of scales.
No additional loss is paid for bringing the two experiments back
to the original spin variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open NonGaussian (betaChi)
open Shift (Pair Test)

variable {U V : Finset Site} {F G : Pair} {γ C D a α : ℝ} {K : ℕ}

theorem Witness.small (h : Witness U V F G) (μ : Spatial.Law) :
    (∫ σ, F σ σ ∂μ.toMeasure) + (∫ σ, ∫ τ, G σ τ ∂μ.toMeasure ∂μ.toMeasure) ≤ 2 := by
  rw [← h.initial μ,value]
  have hc := show Continuous (fun _ : Spins => (1:ℝ)) from continuous_const
  refine (add_le_add (integral_mono (int_diag μ h.slope.continuous hc hc)
    (integrable_const (1:ℝ)) (fun σ => ?_))
    (integral_mono (int_prod μ h.intercept.continuous hc hc)
      (integrable_const (1:ℝ)) (fun p => ?_))).trans ?_
  · simpa only [one_mul] using h.slope_le σ σ
  · simpa only [one_mul] using h.intercept_le p.1 p.2
  simp [one_add_one_eq_two]

theorem Grid.bound (g : Grid) (w : Witness g.core g.shell F G)
    (hc : Contract γ C K) (hm : K ≤ g.m) (hC : 1 ≤ C) (hg : α ≤ 4*γ)
    (h : Crossings a D) (hD : 1 ≤ D) (ha : α ≤ a) (ha₀ : 0 ≤ a) :
    (∫ σ, F σ σ ∂g.law.toMeasure) + (∫ σ, ∫ τ, G σ τ ∂g.law.toMeasure ∂g.law.toMeasure) ≤
      ((g.l:ℝ)+1)^2 * ((3+C^2)*D^2) * g.rate α ^ g.l := by
  rw [mul_assoc]
  refine w.stop (L := g.left) (R := g.right) (g.price_nonneg C D α)
    (fun i j hij => g.success w hc hm hC hg h hD ha ha₀ hij) ?_ ?_
  · intro i j hij
    exact g.terminal w hc hm h hD ha ha₀ (g.left.hit i)
      hij (by omega) (g.left.hit_le g.law i)
  exact g.terminal w hc hm h hD ha ha₀ (g.left.live g.l) (Nat.add_zero _) (by omega) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
end
