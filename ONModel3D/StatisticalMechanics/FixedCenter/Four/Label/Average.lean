module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Control
import Mathlib.Tactic

/-! Average signed estimates over an independent outer draw. The three
section integrability conditions follow from the corresponding joint ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {f g u : X × Y → ℝ} {δ L c : ℝ}

theorem average_left (hs : Integrable f (μ.prod ν)) (ht : Integrable g (μ.prod ν))
    (hc : Integrable u (μ.prod ν))
    (h : ∀ y, Integrable (fun x => f (x,y)) μ → Integrable (fun x => g (x,y)) μ →
      Integrable (fun x => u (x,y)) μ →
      |∫ x, f (x,y) ∂μ| ≤ δ * (L * (∫ x, g (x,y) ∂μ) + c * ∫ x, u (x,y) ∂μ)) :
    |∫ p, f p ∂μ.prod ν| ≤ δ * (L * (∫ p, g p ∂μ.prod ν) + c * ∫ p, u p ∂μ.prod ν) := by
  rw [integral_prod_symm _ hs,integral_prod_symm _ ht,integral_prod_symm _ hc]
  refine Clip.average hs.integral_prod_right ht.integral_prod_right hc.integral_prod_right ?_
  filter_upwards [hs.prod_left_ae,ht.prod_left_ae,hc.prod_left_ae] with a ha hb hu
  exact h a ha hb hu

theorem average_right (hs : Integrable f (μ.prod ν)) (ht : Integrable g (μ.prod ν))
    (hc : Integrable u (μ.prod ν))
    (h : ∀ x, Integrable (fun y => f (x,y)) ν → Integrable (fun y => g (x,y)) ν →
      Integrable (fun y => u (x,y)) ν →
      |∫ y, f (x,y) ∂ν| ≤ δ * (L * (∫ y, g (x,y) ∂ν) + c * ∫ y, u (x,y) ∂ν)) :
    |∫ p, f p ∂μ.prod ν| ≤ δ * (L * (∫ p, g p ∂μ.prod ν) + c * ∫ p, u p ∂μ.prod ν) := by
  rw [integral_prod _ hs,integral_prod _ ht,integral_prod _ hc]
  refine Clip.average hs.integral_prod_left ht.integral_prod_left hc.integral_prod_left ?_
  filter_upwards [hs.prod_right_ae,ht.prod_right_ae,hc.prod_right_ae] with a ha hb hu
  exact h a ha hb hu

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
