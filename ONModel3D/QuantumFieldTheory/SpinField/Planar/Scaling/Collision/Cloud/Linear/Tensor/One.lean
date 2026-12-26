module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Cube.Mirror

/-! A single reflected layer. Reflection swaps the signs on the
left and transports each sampled site through the same lattice plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Replica.Free (Dose mirrorDose)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

def one (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (P N U V : List Dose) : ℝ :=
  (table ν z n (N.map (mirrorDose i k) ++ U) (P.map (mirrorDose i k) ++ V)).re

theorem sample_mirrorDose (i : Fin 3) (k : ℤ) (P : List Dose) (f : List Site → ℝ) :
    sample (P.map (mirrorDose i k)) f =
      sample P (fun p => f (p.map (axisReflection i k))) := by
  induction P generalizing f with
  | nil => rfl
  | cons w P ih =>
    rw [List.map_cons, sample, sum_mirrorDose, sample]
    apply congrArg (sum w)
    funext x
    exact ih (fun p => f (axisReflection i k x :: p))

theorem one_sample (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ)
    (P N A B : List Dose) :
    one ν z n i k P N A B = sample P (fun p => sample N (fun l =>
      sample A (fun a => sample B (fun b =>
        site ν z n (l.map (axisReflection i k) ++ a) (p.map (axisReflection i k) ++ b))))) := by
  simp only [one, table_sample, sample_append, sample_mirrorDose]
  rw [sample_comm P N (fun p l => sample A (fun a => sample B (fun b =>
    site ν z n (l.map (axisReflection i k) ++ a) (p.map (axisReflection i k) ++ b))))]
  apply congrArg (sample N)
  funext l
  exact sample_comm A P (fun a p => sample B (fun b =>
    site ν z n (l.map (axisReflection i k) ++ a) (p.map (axisReflection i k) ++ b)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
end
