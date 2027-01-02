module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Advance

/-! The exterior of the deleted cap is stable under every refinement of a retained layout. Only words supported in that exterior are observed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior

open Network Network.Flow Finset MeasureTheory Critical Reference
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Initial (Separate Tested Admissible Represents Moments)
open Letter.Period.Magnetic.Initial.Window (View)
open Letter.Period.Magnetic.Recovery.Seed (product_normal separate_eq)
open Letter.Period.Magnetic.Recovery
open Network.Flow.Slot (Mass Local)
open Precision.Visit (Same together displacement)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v q B Δ : ℝ} {n k : ℕ}
    {D : Set (Point 2)} {L : Layout F u v n}
    {θ : Wide} {hA : 1 ≤ F.protect} {hu : u < 1/2}
    {o : F.Tables} {R : Mass F v →L[ℝ] ℝ}

structure Inside (D : Set (Point 2)) (B : ℝ) (L : Layout F u v n) : Prop where
  scale : ∀ i, (L.scale i).val ≤ B
  points : ∀ i x, ‖x-L.center i‖ ≤ (L.scale i).val*u → x ∈ D

theorem Inside.refine (h : Inside D B L) (H : Layout F q u k) :
    Inside D B (together L H) := by
  constructor
  · intro x
    obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective x
    simp only [together,Equiv.symm_apply_apply]
    exact (mul_le_of_le_one_right (L.scale i).property.le (H.small j)).trans (h.scale i)
  intro x y hy
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective x
  simp only [together,Equiv.symm_apply_apply] at hy
  refine h.points i y ((norm_sub_le_norm_sub_add_norm_sub y (Precision.Visit.position L H i j)
    (L.center i)).trans ?_)
  rw [add_comm]
  exact (add_le_add le_rfl hy).trans (displacement L H i j)

def Measures (D : Set (Point 2)) (B : ℝ) (θ : Wide) (hA : 1 ≤ F.protect) (hu : u < 1/2)
    (R : Mass F v →L[ℝ] ℝ) (Δ : ℝ) (μ : FieldLaw 2) {A : Type} [Fintype A]
    (Y : A → Mass F u) (U : Reader A) (Z : Field 2 → ℝ) : Prop :=
  ∀ (n : ℕ) (L : Layout F u v n), Inside D B L → ∀ w : Fin n → Field 2 → Field 2,
    (∀ i, View μ Δ (L.scale i) (L.center i) (w i)) → ∀ a : Fin n → A,
      R (L.product θ hA hu (fun i => Y (a i))) =
        ∫ ω, (∏ i, (U.law (w i ω)).mass (a i)) * Z ω ∂μ.toMeasure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior
end
