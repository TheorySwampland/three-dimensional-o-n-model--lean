module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Roll

/-! Pair each coefficient of the moving matrix with its density at the same signed time. The fixed vacuum map uses only the remaining discount. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter Network Resolve
open scoped Topology Classical

variable {X D V E I G U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup I] [NormedSpace ℝ I]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048


variable {P : Type} [MeasurableSpace P] {γ η : ℝ}
local notation "Info" => Table.Map (ℤ × P)
local notation "Entry" => Table.Map P
local notation "Rows" => Both (D →L[ℝ] E)

def row (P : Type) [MeasurableSpace P] (t : ℤ) :
    Table.Map (ℤ × P) →L[ℝ] Table.Map P :=
  Flow.pullback (fun p => (t,p)) (measurable_const.prodMk measurable_id) (fun _ => 1)
    measurable_const zero_le_one fun _ => (abs_one (α := ℝ)).le

theorem row_apply (a : Info) (t : ℤ) (p : P) : row P t a p = a (t,p) := one_mul _

theorem row_le (a : Info) (t : ℤ) : ‖row P t a‖ ≤ ‖a‖ := by
  refine (Table.norm_le (norm_nonneg _)).mpr fun p => ?_
  rw [row_apply]
  exact Table.norm_eval_le _ _

def piece (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (A : Table.Map P →L[ℝ] E →L[ℝ] V) (t : ℤ) :
    Table.Map (ℤ × P) →L[ℝ] Both (D →L[ℝ] E) →L[ℝ] D →L[ℝ] V :=
  (Exterior.slot D 1 0 t).comp (A.comp (row P t))

theorem piece_apply (A : Table.Map P →L[ℝ] E →L[ℝ] V) (t : ℤ) (a : Info) (u : Rows) :
    piece D A t a u = (A (row P t a)).comp (branch t u) := by
  rw [piece,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Exterior.slot_apply,add_zero]
  simp only [weight,one_pow,inv_one,one_mul,one_smul]

theorem piece_bound (A : Table.Map P →L[ℝ] E →L[ℝ] V) (t : ℤ) (a : Info) (u : Rows) :
    ‖piece D A t a u‖ ≤ ‖A‖ * ‖a‖ * ‖u‖ := by
  rw [piece_apply]
  exact (ContinuousLinearMap.opNorm_comp_le ..).trans (mul_le_mul ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (row_le a t) (norm_nonneg _))) (branch_bound _ _)
      (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg a)))

def couple (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (A : Table.Map P →L[ℝ] E →L[ℝ] V) :
    Table.Map (ℤ × P) →L[ℝ] Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] V) :=
  array₂ (piece D A) (norm_nonneg A) (piece_bound A)

theorem couple_read (A : Table.Map P →L[ℝ] E →L[ℝ] V) (a : Info) (u : Rows) (t : ℤ) :
    branch t (couple D A a u) = (A (row P t a)).comp (branch t u) := by
  rw [couple,array₂_read,piece_apply]

def direct (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (η γ : ℝ) (B : E →L[ℝ] V) :
    Both (D →L[ℝ] E) →L[ℝ] Both (D →L[ℝ] V) :=
  (reduce η γ).comp (roll D 1 0 B)

theorem direct_read (hi : η ∈ Set.Ioo (0:ℝ) γ) (B : E →L[ℝ] V) (u : Rows) (t : ℤ) :
    branch t (direct D η γ B u) = weight (η/γ) t • B.comp (branch t u) := by
  rw [direct,ContinuousLinearMap.comp_apply,reduce_read hi,roll_read
    (show (1:ℝ) ∈ Set.Ioc 0 1 from ⟨one_pos,le_rfl⟩),add_zero]
  simp only [weight,one_pow,inv_one,one_mul,one_smul]

theorem mixed (hi : η ∈ Set.Ioo (0:ℝ) γ) (A : Table.Map P →L[ℝ] E →L[ℝ] V)
    (B : E →L[ℝ] V) (a : Info) (u : Rows) :
    matched ((couple D A a + direct D η γ B) u) := by
  have hp : matched (couple D A a u) := array₂_matched ..
  have hq : matched (direct D η γ B u) := reduce_matched hi _
  change ((couple D A a u).2 0 + (direct D η γ B u).2 0) =
    ((couple D A a u).1 0 + (direct D η γ B u).1 0)
  exact congrArg₂ (· + ·) hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
