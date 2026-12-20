module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockSite
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockSignal
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.CellSource

/-! The normalization of longitudinal-zero/sparse.md, lines 3–7 and 83.
The coarse coordinates are a fixed multiple of the subcube readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Longitudinal.Sparse

variable {N : ℕ+}

def weightedSample {I : Type} [Fintype I] (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : Spin N → ℝ) (x : I → Site) (w : I → ℝ) (R : ℝ) (σ : SpinConfiguration N) : ℝ :=
  R ^ (-(5 : ℝ)/2) * ∑ i, w i * (F (σ (x i)) - ∫ τ, F (τ 0) ∂ν.toMeasure)

def blockSample (ν : ProbabilityMeasure (SpinConfiguration N)) (F : Spin N → ℝ)
    (n j : ℕ) (b : Cell j) : SpinConfiguration N → ℝ :=
  weightedSample ν F (blockSite n j b) (fun _ => 1) ((2:ℝ)^n)

def fullSample (ν : ProbabilityMeasure (SpinConfiguration N)) (F : Spin N → ℝ)
    (n : ℕ) : SpinConfiguration N → ℝ :=
  weightedSample ν F (site n) (fun _ => 1) ((2:ℝ)^n)

theorem continuous_weightedSample {I : Type} [Fintype I] (ν : ProbabilityMeasure (SpinConfiguration N))
    {F : Spin N → ℝ} (hF : Continuous F) (x : I → Site) (w : I → ℝ) (R : ℝ) :
    Continuous (weightedSample ν F x w R) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((hF.comp (continuous_apply (x i))).sub continuous_const))

theorem continuous_blockSample (ν : ProbabilityMeasure (SpinConfiguration N))
    {F : Spin N → ℝ} (hF : Continuous F) (n j : ℕ) (b : Cell j) :
    Continuous (blockSample ν F n j b) :=
  continuous_weightedSample ν hF _ _ _

theorem continuous_fullSample (ν : ProbabilityMeasure (SpinConfiguration N))
    {F : Spin N → ℝ} (hF : Continuous F) (n : ℕ) :
    Continuous (fullSample ν F n) :=
  continuous_weightedSample ν hF _ _ _

theorem blockSample_zero (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : Spin N → ℝ) (n : ℕ) (b : Cell 0) : blockSample ν F n 0 b = fullSample ν F n := by
  have h : site 0 b = 0 := by
    ext d
    simp [site]
  have he : blockSite n 0 b = site n := by ext i d; simp [blockSite,h]
  unfold blockSample fullSample
  rw [he]
  rfl

theorem cellCoordinates_signal (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : Spin N → ℝ) {n j : ℕ} (h : j ≤ n) (b : Cell j) (σ : SpinConfiguration N) :
    cellCoordinates n j (cellSignal n F (∫ τ, F (τ 0) ∂ν.toMeasure) σ) b =
      (Real.sqrt ((2:ℝ)^j))^3 * blockSample ν F n j b σ := by
  simpa only [blockSample,weightedSample,one_mul,blockSite,cellSignal] using
    cellCoordinates_apply h (fun i => F (σ i)) (∫ τ, F (τ 0) ∂ν.toMeasure) b

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
