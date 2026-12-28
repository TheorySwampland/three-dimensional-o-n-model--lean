module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Interpolation.Edge
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Cubics in physical coordinates. The same expression covers
the local interpolant and the difference at neighboring centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation

open Critical Filter Finset QFTInfra.Foundation
open Ward.Detector (point)
open scoped Topology ContDiff

open Ward.Cubic (lift poly linear)

def P (a : Spacing) (z : Site) (c : ℝ) (b : Fin 3 → ℝ)
    (A : Fin 3 → Fin 3 → ℝ) (D : Fin 3 → Fin 3 → Fin 3 → ℝ) (p : Point 2) : ℝ :=
  c + ∑ i, (p i - point a z i) * (b i + ∑ j, (p j - point a z j) *
    (A i j + ∑ k, (p k - point a z k) * D i j k))

theorem poly_eq (a : Spacing) (f : Site → ℝ) (z : Site) :
    poly a f z = P a z (f z) (linear a f z)
      (fun i j => diff a i (diff a j f) z / 2)
      (fun i j k => diff a k (diff a i (diff a j f)) z / 6) := rfl

theorem constant_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : E) (p : Point 2) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun _ : Point 2 => c) p‖ ≤ ‖c‖ := by
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ k => rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]; exact norm_nonneg _

theorem coordinate_norm {o p : Point 2} {h : ℝ} (hp : ‖p-o‖ ≤ 6*h)
    (i : Fin 3) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun q : Point 2 => q i - o i) p‖ ≤ 6*h^(1-k) := by
  cases k with
  | zero =>
    rw [Nat.sub_zero,pow_one,norm_iteratedFDeriv_zero]
    exact (norm_le_pi_norm (p-o) i).trans hp
  | succ k =>
    let L : Point 2 →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hL : ‖L‖ ≤ 1 :=
      L.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact norm_le_pi_norm x i
    have he : fderiv ℝ (fun q : Point 2 => q i - o i) = fun _ => L :=
      funext fun q => ((hasFDerivAt_apply (𝕜 := ℝ) i q).sub_const (o i)).fderiv
    rw [← norm_iteratedFDeriv_fderiv,he,show 1-(k+1) = 0 by omega,pow_zero,mul_one]
    exact (constant_norm L p k).trans (hL.trans (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Interpolation
end
