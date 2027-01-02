module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Read.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Compose
import Mathlib.Tactic.Ring

/-! Read every homogeneous coefficient in the affine chart, keeping the constant only in degree zero. The static chart acts on the same original input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


variable {κ : Type} {F : Frame κ} (o : F.Tables) (u : Wide) {ρ : ℝ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {p : Family ℕ X (Table.Map F.Tone)}

variable (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)

def offset (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    Family ℕ X (Table.Map Row) :=
  fun _ => constFormalMultilinearSeries ℝ X (weigh (measurable_stamp F) hρ (start o u))

theorem offset_eval :
    Evaluates l w p (fun _ => weigh (measurable_stamp F) hρ (start o u)) (offset o u hρ X) := by
  refine ⟨bounded_constant _,fun y _ => Agree.eq fun m => .of_forall fun z => ?_⟩
  simp only [values,jet_eq_sum,Finset.sum_range_succ',term,Function.comp_apply,offset,
    constFormalMultilinearSeries_apply_succ,_root_.zero_apply,Finset.sum_const_zero,zero_add]
  rfl

def reference (p : Family ℕ X (Table.Map F.Tone)) : Family ℕ X (Table.Map Row) :=
  offset o u hρ X + Move.read ((weigh (measurable_stamp F) hρ).comp (slope F u)) p

theorem reference_eval (hp : BoundedCoeff l p) :
    Evaluates l w p (fun z => ordinary u hρ (F.put o u.width z)) (reference o u hρ p) := by
  simp only [stationary]
  exact (offset_eval o u hρ).add (Evaluates.linear _ hp)

theorem coordinate (s n : ℕ) (x : Fin n → X) (z : Table.Map F.Tone) (b : Row) :
    offset o u hρ X s n x b + ρ^(stamp F b).natAbs * slope F u z b =
      fee F u ρ b * Read.layer o u b.2 n z := by
  have he (a : Table.Map F.Tone) :
      ρ^(stamp F b).natAbs * start o u b + ρ^(stamp F b).natAbs * slope F u a b =
        fee F u ρ b * Read.scalar o u b.2 a := by
    have h := ordinary_apply u hρ (F.put o u.width a) b
    rw [stationary] at h
    exact h
  cases n with
  | zero => exact he z
  | succ n =>
    have h₀ := he 0
    rw [map_zero,show (0 : Table.Map Row) b = 0 by rfl,mul_zero,add_zero] at h₀
    simp only [offset,constFormalMultilinearSeries_apply_succ,_root_.zero_apply,
      show (0 : Table.Map Row) b = 0 by rfl,zero_add,Read.layer,
      ite_eq_right (Nat.succ_ne_zero _),mul_sub]
    rw [← he z,← h₀,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift
end
