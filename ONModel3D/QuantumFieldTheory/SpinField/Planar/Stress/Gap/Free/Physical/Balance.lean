module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Balance

/-!
# Radial adjoints for the reflected magnetic section

The Ward derivative and the derivative of the Hilbert inner product
describe the same curve. Equating them identifies the adjoint of a
translation on the combined charged and magnetic insertion.
-/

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
open Grading.Shift (Nil)
open Tower.Charge.Chart (physical passive translation_ward)
open Multipole
open Tier.Ward (Velocity)
local notation "J₂" => Tower.Motion.coord 2

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {c : Fin 2} {φ : Section P.carrier V}

open Insertion.Radial (factor_zero factor_deriv)
open WardFlux (specialField)

theorem response_inner (Δ : ℝ) (ψ : Section E V) (i : Fin 3) (x y : E)
    (hv : Good v) (hw : Good w) :
    HasDerivAt (response Δ ψ x y v w i)
      (2*Δ*w i * ⟪ψ.val x v,ψ.val y w⟫_ℝ +
        (⟪ψ.val x v,fderiv ℝ (ψ.val y) w (specialField w i)⟫_ℝ +
         ⟪fderiv ℝ (ψ.val x) v (-(axis i)),ψ.val y w⟫_ℝ)) 0 := by
  have hv' : HasFDerivAt (ψ.val x) (fderiv ℝ (ψ.val x) v) (line v i 0) := by
    rw [line_zero]
    exact (Jet.diff ψ x hv).hasFDerivAt
  have hw' : HasFDerivAt (ψ.val y) (fderiv ℝ (ψ.val y) w) (curve w i 0) := by
    rw [curve_zero]
    exact (Jet.diff ψ y hw).hasFDerivAt
  have hd := (factor_deriv Δ hw.1 i).mul
    ((hv'.comp_hasDerivAt 0 (line_deriv v i)).inner ℝ
      (hw'.comp_hasDerivAt 0 (curve_deriv hw i)))
  simp only [Function.comp_def,line_zero,curve_zero,factor_zero Δ hw.1,one_mul] at hd
  exact hd

theorem balanced_of_response (A : Action E) (Δ : ℝ) (ψ : Section E V)
    (hd : ∀ (i : Fin 3) (x y : E) {v w : Point 2}, Good v → Good w →
      HasDerivAt (response Δ ψ x y v w i)
        (-⟪ψ.val (A.P i x) v,ψ.val y w⟫_ℝ + ⟪ψ.val x v,ψ.val (A.K i y) w⟫_ℝ) 0) :
    Jet.Balanced A Δ ψ := by
  intro i x y v w hv hw
  have he := (hd i x y hv hw).unique (response_inner Δ ψ i x y hv hw)
  simp only [Jet.value,Velocity.act,Velocity.field,Jet.rate,zero_smul,add_zero,
    inner_add_left,inner_add_right,real_inner_smul_right,map_neg,inner_neg_left,inner_neg_right]
  rw [map_neg,inner_neg_left] at he
  linarith only [he]

variable {F}

theorem Realized.balanced (h : Realized F c φ) :
    Jet.Balanced F.action Δ (Jet.frame φ (F.filtration.levels.nil P.quotient.covers 2)) :=
  balanced_of_response _ _ _ fun i x y _ _ hv hw => h.response_deriv _ i x y hv hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
