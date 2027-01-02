module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Bilinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Inject
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A signed translation and one matrix coefficient. The ratio of the two time weights is part of the map, and the cost depends only on the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open scoped Classical

set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000

variable {X E V U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {C γ : ℝ}

def slot (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (γ : ℝ) (m n : ℤ) :
    (E →L[ℝ] V) →L[ℝ] Both (X →L[ℝ] E) →L[ℝ] X →L[ℝ] V :=
  (weight γ n * (weight γ (n+m))⁻¹) •
    (((ContinuousLinearMap.compL ℝ _ _ _).flip (branch (n+m))).comp
      (ContinuousLinearMap.compL ℝ X E V))

theorem slot_apply (γ : ℝ) (m n : ℤ) (A : E →L[ℝ] V) (u : Both (X →L[ℝ] E)) :
    slot X γ m n A u =
      (weight γ n * (weight γ (n+m))⁻¹) • A.comp (branch (n+m) u) := rfl

theorem slot_bound (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (m n : ℤ) (A : E →L[ℝ] V)
    (u : Both (X →L[ℝ] E)) :
    ‖slot X γ m n A u‖ ≤ (weight γ m)⁻¹ * ‖A‖ * ‖u‖ := by
  have hs : weight γ n ≤ (weight γ m)⁻¹ * weight γ (n+m) := by
    simpa only [pow_one] using cost hγ.1 hγ.2
      (le_refl (weight γ m) : weight γ m ≤ γ^m.natAbs) (weight_pos hγ.1 m)
      n m 1 (by rw [mul_one])
  have hp := weight_pos hγ.1 (n+m)
  have hq := weight_pos hγ.1 n
  rw [slot_apply,norm_smul,Real.norm_of_nonneg (by positivity),mul_assoc (weight γ m)⁻¹]
  exact mul_le_mul ((mul_inv_le_iff₀ hp).mpr hs)
    ((A.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (branch_bound _ _) (norm_nonneg _)))
    (norm_nonneg _) (inv_nonneg.mpr (weight_pos hγ.1 _).le)

def roll (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (γ : ℝ) (m : ℤ) :
    (E →L[ℝ] V) →L[ℝ] Both (X →L[ℝ] E) →L[ℝ] Both (X →L[ℝ] V) :=
  if h : γ ∈ Set.Ioc (0:ℝ) 1 then
    array₂ (slot X γ m) (inv_nonneg.mpr (weight_pos h.1 _).le) (slot_bound h m)
  else 0

theorem roll_price (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (m : ℤ)
    (A : E →L[ℝ] V) (u : Both (X →L[ℝ] E)) :
    ‖roll X γ m A u‖ ≤ (weight γ m)⁻¹ * ‖A‖ * ‖u‖ := by
  rw [roll,dite_eq_left hγ,Prod.norm_def]
  have h := (weight_pos hγ.1 m)
  exact max_le (Flow.Seq.norm_of (by positivity) (fun i : ℕ => slot_bound hγ m i A u))
    (Flow.Seq.norm_of (by positivity) (fun i : ℕ => slot_bound hγ m (-(i:ℤ)) A u))

theorem roll_matched (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (m : ℤ) (A : E →L[ℝ] V)
    (u : Both (X →L[ℝ] E)) : matched (roll X γ m A u) := by
  rw [roll,dite_eq_left hγ]
  exact array₂_matched ..

theorem roll_read (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (m : ℤ) (A : E →L[ℝ] V)
    (u : Both (X →L[ℝ] E)) (n : ℤ) :
    branch n (roll X γ m A u) =
      (weight γ n * (weight γ (n+m))⁻¹) • A.comp (branch (n+m) u) := by
  rw [roll,dite_eq_left hγ,array₂_read,slot_apply]

theorem roll_sync (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (m : ℤ) (A : E →L[ℝ] V)
    (u : Both (X →L[ℝ] E)) : roll X γ m A (sync u) = roll X γ m A u := by
  refine both_ext (roll_matched hγ ..) (roll_matched hγ ..) fun n => ?_
  rw [roll_read hγ,roll_read hγ,sync_read]

theorem roll_at (hγ : γ ∈ Set.Ioc (0:ℝ) 1) (m : ℤ) (A : E →L[ℝ] V)
    (u : Both (X →L[ℝ] E)) (n : ℤ) (x : X) :
    unweight γ n (roll X γ m A u) x = A (unweight γ (n+m) u x) := by
  rw [unweight,roll_read hγ,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    smul_smul,← mul_assoc,inv_mul_cancel₀ (weight_pos hγ.1 n).ne',one_mul,unweight,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
