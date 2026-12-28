module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Ward

/-! # The two tower actions under chart translations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

open Grading (Action)
open Tower.Charge.Chart (physical passive translation_ward)
open Multipole
open Tier.Ward (Velocity)
local notation "J₂" => Tower.Motion.coord 2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : Fin 2} {φ : Section P.carrier V}

theorem active_shift {A : Action E} (h : A.Law) (hn : Grading.Shift.Nil (A.K 2))
    (i : Fin 3) (x : E) :
    velocity (physical A) i (Grading.Shift.exp hn x) = -Grading.Shift.exp hn (A.P i x) := by
  by_cases hi : i = 2
  · subst i
    rw [velocity,ite_eq_left rfl,h.normal_bracket.conjugate hn]
    simp only [physical,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply,
      LinearMap.smul_apply]
    abel
  rw [velocity,ite_eq_right hi,Tower.Charge.Chart.physical_rotation,
    (h.tangent_bracket hi).conjugate hn]
  simp only [physical,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.neg_apply,
    LinearMap.smul_apply,neg_smul]
  abel

theorem passive_shift (hn : Grading.Shift.Nil (F.action.K 2)) (i : Fin 3) (y : P.carrier) :
    passive F.action i (F.symmetry.rotate J₂ (Grading.Shift.exp hn y)) =
      F.symmetry.rotate J₂ (Grading.Shift.exp hn (F.action.K i y)) := by
  rw [F.filtration.law.lower_commutes hn]
  have h := F.filtration.covariant.special J₂ i (Grading.Shift.exp hn y)
  by_cases hi : i = 2
  · subst i
    simpa [passive,Tier.Ward.Covariant.sign,Tower.Motion.coord,direction] using h.symm
  simpa [passive,Tier.Ward.Covariant.sign,Tower.Motion.coord,direction,hi] using h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
