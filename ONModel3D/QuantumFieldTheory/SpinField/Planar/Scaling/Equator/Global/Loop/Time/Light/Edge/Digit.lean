module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Result

/-! # Genuine local matrices at a fixed angular resolution -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open scoped Matrix.Norms.L2Operator

attribute [local irreducible] restrict

variable (hν : IsFreeBoundaryState betaChi ν)

def digit (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    Whole ν →L[ℂ] Whole ν := (Coarse.representation hν s M).choose

set_option maxHeartbeats 680000 in
theorem digit_bound (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    ‖digit hν s M‖ ≤ ‖M‖ := by
  unfold digit
  exact (Coarse.representation hν s M).choose_spec.1

set_option maxHeartbeats 1600000 in
theorem digit_strong (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ)
    (l : Filter ℕ) (x : Whole ν) :
    Tendsto (fun p => ‖Coarse.act s M p (restrict ν p x) -
      restrict ν p (digit hν s M x)‖) (mesh l) (𝓝 0) := by
  let e := Coarse.representation hν s M
  exact e.choose_spec.2 l x

private theorem zero_op {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (h : ‖T‖ ≤ 0) : T = 0 := norm_le_zero_iff.mp h

theorem digit_zero (s : Finset Bit) : digit hν s 0 = 0 := by
  have h := digit_bound hν s 0
  rw [norm_zero] at h
  exact zero_op (H := Whole ν) _ h

/-- Genuine fixed-depth operators at one spatial scale, with the norm
bound imposed on the finite matrix before taking any Hilbert limit. -/
def Fixed (B : Finset Sweep.Site) (K : ℝ) (T : Whole ν →L[ℂ] Whole ν) : Prop :=
  ∃ (d : ℕ) (M : Matrix (Row (block d B)) (Row (block d B)) ℂ),
    ‖M‖ ≤ K ∧ digit hν (block d B) M = T

theorem Fixed.bound {B : Finset Sweep.Site} {K : ℝ}
    {T : Whole ν →L[ℂ] Whole ν} (h : Fixed hν B K T) : ‖T‖ ≤ K := by
  obtain ⟨d,M,hM,rfl⟩ := h
  exact (digit_bound hν (block d B) M).trans hM

theorem fixed_zero (B : Finset Sweep.Site) {K : ℝ} (hK : 0 ≤ K) :
    Fixed hν B K 0 := ⟨0,0,by rwa [norm_zero],digit_zero hν _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
