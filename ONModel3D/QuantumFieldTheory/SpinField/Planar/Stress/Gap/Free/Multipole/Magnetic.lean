module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Exclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Balance
import Mathlib.Tactic.FinCases

/-! # Primary labels and their framed magnetic sections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Tier (Space basis)
open scoped Topology InnerProductSpace
open Tower.Charge (Realization)
open Physical (Realized norm_point)
open Jet (Section)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {Δ B d : ℝ} {m : ℕ} {x : P.carrier}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ : Section P.carrier H} {i : Fin 2}
    (F : Realization P Δ B)

/-- The finite-degree primary labels at a fixed Casimir eigenvalue. -/
def sector (m : ℕ) (d : ℝ) (x : P.carrier) : Prop :=
  x ∈ P.quotient.space 3 ∧ F.action.Primary d x ∧ F.action.Spin m x

def carried (φ : Section P.carrier H) : Section P.carrier H :=
  Jet.frame φ (F.filtration.levels.nil P.quotient.covers 2)

theorem carried_eq (φ : Section P.carrier H) (hp : F.action.Primary d x) :
    (carried F φ).val x = φ.val x := Jet.frame_primary φ _ hp

theorem sector.free (he : Endpoint m d) (hx : sector F m d x) :
    F.action.laplace x = 0 :=
  he.free F.filtration.radial.choose_spec F.filtration.law hx.2.1 hx.2.2

private theorem spin_rotate {V : Type} [AddCommGroup V] [Module ℝ V]
    {A : Grading.Action V} {y : V} (h : A.Law) (hy : A.Spin m y) (a b : Fin 3) :
    A.Spin m (A.M a b y) := by
  have h0 : A.Spin m 0 := by simp [Grading.Action.Spin,Grading.Action.casimir]
  have hu (i : Fin 3) : A.Spin m (A.T i y) := by
    unfold Grading.Action.Spin at *
    rw [h.casimir_T,hy,map_smul]
  have hv (i : Fin 3) : A.Spin m (-A.T i y) := by
    change A.casimirMap (-A.T i y) = _ • (-A.T i y)
    rw [map_neg,smul_neg]
    exact congrArg Neg.neg (hu i)
  fin_cases a <;> fin_cases b
  · exact h0
  · exact hu 2
  · exact hv 1
  · exact hv 2
  · exact h0
  · exact hu 0
  · exact hu 1
  · exact hv 0
  exact h0

theorem sector.family (hφ : Realized F i φ) (m : ℕ) (d : ℝ) :
    Jet.Family F.action Δ d m (carried F φ) (sector F m d) := by
  have h := F.filtration.law
  refine ⟨h,hφ.balanced,fun hx => hx.2.1,fun hx => hx.2.2,?_⟩
  intro x hx a b
  refine ⟨?_,hx.2.1.rotation h a b,spin_rotate h hx.2.2 a b⟩
  simpa only [Tier.Ward.Velocity.act,Tier.Ward.Velocity.degree,Nat.cast_one,
    add_sub_cancel_right] using F.filtration.degree (.M a b) 3 x hx.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole
end
