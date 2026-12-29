module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WallTail

/-! Pair a change of local readings with an arbitrary nonnegative
external insertion. Only the charge on the separating rim enters
the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat

open Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed (IsBoundedObservable)

variable {X Y Z G H : Reading} {D A B : Set Site} {T : Finset Site} {C ε : ℝ}

/-- Comparison after multiplication by any bounded positive function
of the separating spins. -/
def Cost (D : Set Site) (G H : Reading) (ε : ℝ) : Prop :=
  ∀ U : Reading, Valid U → DependsOn U D →
    |(∫ σ, G σ * U σ ∂vacuum) - ∫ σ, H σ * U σ ∂vacuum| ≤ ε

theorem Cost.predict (h : Cost D G H ε) (hg : Valid G) (hh : Valid H) :
    Cost D (predictOld D G) (predictOld D H) ε := by
  intro U hu hd
  rw [← projected_integral (hg.int vacuum) hu.1 hd ((hg.mul hu).int vacuum),
    ← projected_integral (hh.int vacuum) hu.1 hd ((hh.mul hu).int vacuum)]
  exact h U hu hd

theorem Cost.loss (h : Cost D G H ε) (hg : Valid G) (hh : Valid H)
    (hG : DependsOn G D) (hH : DependsOn H D) :
    (∫ σ, |G σ - H σ| ∂vacuum) ≤ 2*ε := by
  let U : Reading := fun σ => if H σ ≤ G σ then 1 else 0
  let V : Reading := fun σ => if H σ ≤ G σ then 0 else 1
  have hu : Valid U := by
    refine ⟨Measurable.ite (measurableSet_le hh.1 hg.1)
      measurable_const measurable_const,fun σ => ?_⟩
    unfold U
    split <;> simp
  have hv : Valid V := by
    refine ⟨Measurable.ite (measurableSet_le hh.1 hg.1)
      measurable_const measurable_const,fun σ => ?_⟩
    unfold V
    split <;> simp
  have h₁ := (abs_le.mp (h U hu (fun _ _ he => by unfold U; rw [hG he,hH he]))).2
  have h₂ := (abs_le.mp (h V hv (fun _ _ he => by unfold V; rw [hG he,hH he]))).1
  have he (σ) : |G σ - H σ| =
      (G σ * U σ - H σ * U σ) - (G σ * V σ - H σ * V σ) := by
    unfold U V
    split
    · rename_i h₃
      simp [abs_of_nonneg (sub_nonneg.mpr h₃)]
    · rename_i h₃
      simp [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h₃))]
  simp_rw [he]
  have hgu := (hg.mul hu).int vacuum
  have hgv := (hg.mul hv).int vacuum
  have hhu := (hh.mul hu).int vacuum
  have hhv := (hh.mul hv).int vacuum
  rw [integral_sub (hgu.sub' hhu) (hgv.sub' hhv),integral_sub hgu hhu,integral_sub hgv hhv]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat
end
