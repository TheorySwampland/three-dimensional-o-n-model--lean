module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Infinity

/-!
# Lowest odd contribution in a charged word

The two positive points are zero and the first displacement. The
negative point is the second displacement. The coefficient is a
four-point limit and is shared by all separated exterior words.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge

open Critical Critical.Interaction Scaling.Collision NonGaussian Filter
open QFTInfra.Foundation MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian.Harmonic.Spatial (point)
open Scaling.Collision.Ring (spinUnit)
open scoped Topology ComplexConjugate


variable {ν : State} {z : UnitFn} {K : Kernel 2} {Δ c : ℝ} {u v : Point 2}

theorem Channel.fusion (hc : Channel ν z K Δ c) (hk : Conformal K Δ)
    (hK : ∀ l y, Function.Injective y → ContinuousAt (K 4 l) y)
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ L : ℝ, ∀ P N : List (Point 2), (0 :: (P ++ N)).Nodup →
      Tendsto (fun s : ℝ => s ^ (2 * Δ) *
        reading K c (0 :: (s • u) :: P) ((s • v) :: N)) (𝓝[>] 0)
        (𝓝 (L * reading K c (0 :: P) N)) := by
  obtain ⟨L, hL⟩ := Infinity.reference_limit hk hK hu hv huv c
  refine ⟨L, fun P N hs => ?_⟩
  have ht := (Fold.residual_tendsto hc hs hu hv huv).add
    (hL.mul_const (reading K c (0 :: P) N))
  rw [zero_add] at ht
  refine ht.congr fun s => ?_
  rw [Fold.residual, mul_sub, ← mul_assoc, sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Charge
end
