module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Pair

/-! # The physical product against a single joint exterior observation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}
open Ultra Recover

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

variable {P : Patch} {X Y : operators Wave.Layer} {s : ℝ}

private theorem compress_left (hP : Framed V t P) (hX : Wave.On V P X)
    (Y : operators Wave.Layer) (x y : Hilbert hν hv ht) :
    ⟪inject hν hv ht x,(clock hν t).compress V X
      ((clock hν t).compress V Y (inject hν hv ht y))⟫_ℂ =
      ⟪x,observe hν hv ht X (observe hν hv ht Y y)⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left ((clock hν t).compress V X),
    ← ContinuousLinearMap.star_eq_adjoint,inject_star_observe hν hv ht hP hX,
    ← pullback_inner,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rfl

private theorem compress_right (hP : Framed V t P) (hX : Wave.On V P X)
    (Y : operators Wave.Layer) (x y : Hilbert hν hv ht) :
    ⟪inject hν hv ht x,(clock hν t).compress V Y
      ((clock hν t).compress V X (inject hν hv ht y))⟫_ℂ =
      ⟪x,observe hν hv ht Y (observe hν hv ht X y)⟫_ℂ := by
  rw [inject_observe hν hv ht hP hX,← pullback_inner]
  rfl

theorem tested_product (hs : 0 < s) (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested hν hv ht s X Y) (hP : Framed V t P) (hX : Wave.On V P X)
    (x y : Hilbert hν hv ht) :
    ⟪realize hν hv ht x,operator V X (operator V Y (realize hν hv ht y))⟫_ℂ =
        ⟪x,observe hν hv ht X (observe hν hv ht Y y)⟫_ℂ ∧
    ⟪realize hν hv ht x,operator V X (operator V Y (realize hν hv ht y))⟫_ℂ =
        ⟪x,observe hν hv ht Y (observe hν hv ht X y)⟫_ℂ := by
  obtain ⟨hl,hr⟩ := tested_pair hν hv ht hs hc h x y
  exact ⟨hl.trans (compress_left hν hv ht hP hX Y x y),
    hr.trans (compress_right hν hv ht hP hX Y x y)⟩

theorem tested_commute (hs : 0 < s) (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested hν hv ht s X Y) (hP : Framed V t P) (hX : Wave.On V P X) :
    Commute (observe hν hv ht X) (observe hν hv ht Y) := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  obtain ⟨hl,hr⟩ := tested_product hν hv ht hs hc h hP hX x y
  exact hl.symm.trans hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
