module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Label

/-!
# The Ward derivative of the compensated Gram entry

Only the velocity of the first charge and the reflected special
conformal generator of the second charge survive when the two
magnetic positions are translated together.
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

open Insertion.Radial (factor factor_zero factor_deriv)

def response (Δ : ℝ) (φ : Section E V) (x y : E) (v w : Point 2)
    (i : Fin 3) (r : ℝ) : ℝ :=
  factor Δ w i r * ⟪φ.val x (line v i r),φ.val y (curve w i r)⟫_ℝ

variable {F}

theorem Realized.response_deriv (h : Realized F c φ)
    (hn : Nil (F.action.K 2)) (i : Fin 3) (x y : P.carrier) (hv : Good v) (hw : Good w) :
    let ψ := Jet.frame φ hn
    HasDerivAt (response Δ ψ x y v w i)
      (-⟪ψ.val (F.action.P i x) v,ψ.val y w⟫_ℝ +
        ⟪ψ.val x v,ψ.val (F.action.K i y) w⟫_ℝ) 0 := by
  let T := Grading.Shift.exp hn
  let J := F.symmetry.rotate J₂
  let l := fun _ : Fin 2 => c
  have ht := translation_ward F l (T x) (J (T y)) (pair_admissible hv hw) i
  have hd := (ht.scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)).const_mul
    (radius w ^ (-2*Δ))
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [T,J,l,Jet.frame_eq]
    rw [active_shift F.filtration.law hn,passive_shift F hn,smul_eq_mul]
    have hu := h.gram (-Grading.Shift.exp hn (F.action.P i x)) (Grading.Shift.exp hn y) hv hw
    rw [map_neg,Pi.neg_apply,inner_neg_left] at hu
    rw [hu,h.gram _ _ hv hw]
    ring
  filter_upwards [path_good hv hw i] with r hr
  dsimp only [response,Jet.frame_eq,Function.comp_apply]
  rw [h.gram _ _ hr.1 hr.2,← mul_assoc,factor_cancel Δ hw i hr.2,path_translate]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
