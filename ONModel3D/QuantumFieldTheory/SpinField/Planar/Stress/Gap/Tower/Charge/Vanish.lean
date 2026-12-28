module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Low.Result

/-! # Vanishing of every special conformal charge at the cubic level -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier.Ward (Velocity)
open Shell.Visitor (Schedule)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C p : ℝ}
    {n : ℕ → ℕ} {R : ℕ → ℕ+} {v : Velocity} {U U' : PointSource n}
    {hn : Tendsto n atTop atTop} {hs : Schedule Δ B z (mesh ∘ n) R C}
    {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {m : ℕ} {y : Config 2 m} {g : Point 2 → ℝ}

open Construction.Displacement.Report (SingleBox)

namespace Realization

variable (F : Realization P Δ B)

include F in
theorem lower_zero (hv : LowerVacuum ν (magneticTests z)) :
    P.quotient.space 2 = ⊥ := by
  obtain ⟨_,ha,h4,_⟩ := fourthAndTail P.free F.readings.twist
  exact P.quotient_lower F.readings.growing hv h4 ha le_rfl

theorem special_zero (hv : LowerVacuum ν (magneticTests z))
    {x : P.carrier} (hx : x ∈ P.quotient.space 3) (j : Fin 3) : F.action.K j x = 0 := by
  have he := F.filtration.lower j 3 x hx
  rw [show (3 : ℝ)-1 = 2 by norm_num,F.lower_zero hv] at he
  exact he

/-- There may be arbitrary extra point, spin and stress labels in
the word. Only the marked point is required to have degree three. -/
theorem special_charge (hv : LowerVacuum ν (magneticTests z))
    (l : Fin m → F.Label) (hy : Function.Injective y) (i : Fin m)
    (x : E) (hx : l i = F.point x) (hd : x ∈ P.space 3) (j : Fin 3)
    (hg : Isolates y i g) :
    charge F.kernel F.stress l y (fun w => (Velocity.K j).field (w-y i)) g = 0 := by
  rw [F.slot l hy i x hx (.K j) hg,Velocity.act,
    F.special_zero hv (P.project_degree.mpr hd)]
  exact word_null F.readings F.joint F.degree F.point_eq l i hy (P.null.zero_mem)

theorem special_shell (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hs : SingleBox ν) (l : Fin m → F.Label) (hy : Function.Injective y) (i : Fin m)
    (x : E) (hx : l i = F.point x) (hd : x ∈ P.space 3) (j : Fin 3) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), charge F.kernel F.stress l y
      (fun w => (Velocity.K j).field (w-y i)) (Visitor.Global.scaled (y i) r) = 0 := by
  have hv := lower_of_singleBox P.free hS h F.readings.twist hs
  exact (isolated_small hy i).mono fun _ hg => F.special_charge hv l hy i x hx hd j hg

end Realization

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
