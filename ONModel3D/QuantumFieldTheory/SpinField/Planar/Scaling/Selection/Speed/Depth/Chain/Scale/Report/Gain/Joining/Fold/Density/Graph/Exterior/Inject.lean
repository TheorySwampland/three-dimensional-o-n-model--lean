module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Laurent.Scale
import Mathlib.Tactic.Positivity

/-! A left inverse for the convolution on the whole two-sided weighted history. The only projection on the right identifies the two copies of time zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open scoped Classical

variable {X E V U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {C γ : ℝ}

variable {ι : Type*} {σ : ι → ℤ} {A : ι → E →L[ℝ] V}

def unweight (γ : ℝ) (n : ℤ) (u : Both (X →L[ℝ] E)) (x : X) : E :=
  (weight γ n)⁻¹ • branch n u x

theorem cancel_weight (hγ : 0 < γ) (u : Both (X →L[ℝ] E)) (x : X) (n : ℤ) :
    weight γ n * ‖unweight γ n u x‖ = ‖branch n u x‖ := by
  have hw := weight_pos hγ n
  rw [unweight,norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc,
    mul_inv_cancel₀ hw.ne',one_mul]

theorem rated_unweight (hγ : 0 < γ) (u : Both (X →L[ℝ] E)) (x : X) :
    Rated γ (fun n => unweight γ n u x) (‖u‖*‖x‖) := by
  intro n
  rw [cancel_weight hγ]
  exact ((branch n u).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (branch_bound _ _) (norm_nonneg x))

def Corresponds (σ : ι → ℤ) (A : ι → E →L[ℝ] V) (γ : ℝ)
    (P : Both (X →L[ℝ] E) →L[ℝ] Both (X →L[ℝ] V)) : Prop :=
  ∀ u n x, HasSum (fun j => A j (unweight γ (n+σ j) u x))
    (unweight γ n (P u) x)

theorem controlled (hC : 1 ≤ C) (hγ : 0 < γ) (hb : Laurent.Bound σ A γ C)
    (P : Both (X →L[ℝ] E) →L[ℝ] Both (X →L[ℝ] V))
    (hp : Corresponds σ A γ P) (u : Both (X →L[ℝ] E)) (n : ℤ) :
    ‖branch n u‖ ≤ C * ‖P u‖ := by
  have hc := zero_le_one.trans hC
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [mul_assoc,← cancel_weight hγ]
  exact hb (rated_unweight hγ u x) (rated_unweight hγ (P u) x)
    (fun m => hp u m x) n

theorem injective [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (hC : 1 ≤ C) (hγ : 0 < γ) (hb : Laurent.Bound σ A γ C)
    (P : Both (X →L[ℝ] E) →L[ℝ] Both (X →L[ℝ] V))
    (hp : Corresponds σ A γ P) :
    ∃ L : Both (X →L[ℝ] V) →L[ℝ] Both (X →L[ℝ] E), L.comp P = sync := by
  exact factor_array P (ContinuousLinearMap.id ℝ _) (zero_le_one.trans hC)
    (controlled hC hγ hb P hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
