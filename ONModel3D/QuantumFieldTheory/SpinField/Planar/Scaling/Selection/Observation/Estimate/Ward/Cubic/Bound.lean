module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Fourth

/-! # A fourth derivative bound on the smooth potential from four lattice differences -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Discrete (diff)
open Detector (point)
open QFTInfra.Foundation
open scoped ContDiff Topology

open Construction.Displacement renaming step → axisStep
open Construction.Displacement (step_mem negative_mem)

variable {a : Spacing} {f g : Site → ℝ} {B C : ℝ} {n : ℕ}

open Discrete.Cover.Interpolation (point_sub scaled fourth extend)

theorem step_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : Spacing} {B : ℝ} {f : Site → ℝ},
      a.val ≤ 1 → Regular a B 4 f → ∀ z i p, ‖p-point a z‖ ≤ 5*a.val →
      ∀ k ≤ 4, ‖iteratedFDeriv ℝ k (fun x => poly a f (z+axisStep i) x - poly a f z x) p‖ ≤
        C*B*a.val^(4-k) := by
  obtain ⟨C,hC,hs⟩ := scaled
  refine ⟨C,hC,?_⟩
  intro a B f ha hf z i p hp k hk
  rw [poly_change]
  refine hs ha hf.nonneg (hf.constant_error z i) (hf.linear_error z i) (hf.quad_error z i)
    (hf.cubic_error z i) ?_ k hk
  refine (norm_sub_le_norm_sub_add_norm_sub _ (point a z) _).trans ?_
  rw [point_sub,norm_sub_rev z (z+axisStep i),add_sub_cancel_left]
  have hb := mem_box_norm.mp (step_mem i)
  rw [Nat.cast_one] at hb
  linarith only [hp,mul_le_mul_of_nonneg_left hb a.property.le]

theorem bound :
    ∃ L : ℝ, 0 < L ∧ ∀ {a : Spacing} {M : ℕ} {f : Site → ℝ} {B : ℝ},
      a.val ≤ 1 → 9 ≤ M → (∀ y ∉ box (M-9), f y = 0) → Regular a B 4 f →
      ∀ k ≤ 4, ∀ p, ‖iteratedFDeriv ℝ k (extend a M f) p‖ ≤ L*B := by
  obtain ⟨C,hC,hs⟩ := step_bound
  obtain ⟨D,hD,hd⟩ := fourth
  refine ⟨D * (1+C),by positivity,?_⟩
  intro a M f B ha hM hf hR k hk p
  exact (hd ha hM hf hR (mul_nonneg hC.le hR.nonneg) (hs ha hR) k hk p).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Cubic
end
