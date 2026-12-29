module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.CellStep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.RowWall

/-! A fixed row of magnetic cuts gives a common local comparison for
all sufficiently fine meshes. The enclosing rim may move with the
observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory Critical Uniqueness QFTInfra.Foundation
open NonGaussian (betaChi)
open scoped Topology
open Recovery.Block
open Recovery.Cell (information read Row)
open Recovery.Block.Unit (Moving)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {V : Set (Point 2)} {A : ℕ → Set Site} {I : ℕ → Finset Site}
    {b : ℕ → Recovery.Cut} {δ ε : ℝ}

def row (h : Realizes ν S p u Q) (b : ℕ → Recovery.Cut) (k n : ℕ) (σ : Spin) :=
  read b k (Window.normalized h n σ)

theorem moving_cell (h : Realizes ν S p u Q)
    (hQ : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hv : Moving V (Window.mesh h) A) (hb : Generates V Q b)
    (ha : ∀ᶠ n in atTop, A n ⊆ I n)
    (hδ : 0 < δ) (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, ∀ y ∈ rim (I n),
      δ ≤ (Window.mesh h n).val * ‖x-y‖) (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      DependsOn (row h b k n) (A n) ∧
      LocalStep (I n) (A n ∪ rim (I n)) (refreshCell (A n) (row h b k n)) ε := by
  have ht : ν.toMeasure = vacuum := congrArg ProbabilityMeasure.toMeasure
    (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)
  have hn := vanishing_reciprocal h.strict h.pos
  let B (n) := (rim (I n) : Set Site)
  have hg := hv.physical (B := B) hn hδ hs
  have ho := hv.one (B := B) hν hS hn h.limit.1 hQ hb hδ hs
  obtain ⟨_,_,K,hk⟩ := hg.densities hν
  have hJ := hk.mono fun _ hi => hi.1
  have hp := Distance.estimate hν hS hg hJ ho ε he
  have hm := Distance.local_record hS (probeUnit ν S p) hb hv.contains
  rw [ht] at hp hJ
  filter_upwards [hp,hm] with k h₁ h₂
  filter_upwards [ha,hJ,h₁,h₂] with n h₃ h₄ h₅ h₆
  have hu : Measurable[information (A n)] (row h b k n) := h₆
  refine ⟨?_,cell_step h₃ hu h₄ h₅.le⟩
  rw [Recovery.Cell.information_eq] at hu
  exact StatisticalMechanics.CenterPlane.dependsOn_of_observed hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
