module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor.Gram
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push

/-! The two copies are independent at zero stack length. Each factor
retains its own endpoint samples and assigned exterior legs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree

open NonGaussian
open List (replicate)
open Cloud (Stage spot sample site table tags_legs table_sample sample_append sample_comm
  sample_const_mul sample_mul)
open Replica (tags)
open Replica.Free (Dose Legs)
open Collision.Evolution (read draw test_power)
open Collision.Ring (Stack)

variable {ν : State}

private noncomputable def sampled (ν : State) (z : UnitFn) (n : ℕ)
    (A : List Dose) (p q : List Site) :=
  sample A fun x => site ν z n (x ++ p) q

private theorem sampled_table (ν : State) (z : UnitFn) (n : ℕ) (A P N : List Dose) :
    (table ν z n (A ++ P) N).re =
      sample P (fun p => sample N fun q => sampled ν z n A p q) := by
  rw [table_sample, sample_append, sample_comm A P
    (fun x p => sample N (fun q => site ν z n (x ++ p) q))]
  exact congrArg (sample P) (funext fun p => sample_comm A N
    (fun x q => site ν z n (x ++ p) q))

private theorem read_split (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn)
    (a : Stage) (U V : Legs) (i j : ℕ) :
    read ν z Stack.empty false a U V i j =
      sampled ν z a.2 (replicate i (spot 0 a)) (tags true U) (tags true V) *
      sampled ν z a.2 (replicate j (spot 0 a)) (tags false U) (tags false V) := by
  rw [Evolution.read, test_power]
  simp only [draw, Vertical.center, Bool.false_eq_true, ite_false, Stack.read_empty hν,
    Terminal.tags_append, tags_legs, Bool.true_eq_false, ite_true, List.nil_append,
    List.append_nil, sample_const_mul, sample_mul, sampled]

/-- Splitting the exterior assignments commutes with independently
sampling the positive endpoint windows on the two copies. -/
theorem read_empty (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (a : Stage)
    (P N : List Dose) (i j : ℕ) :
    Odd.exterior P N (fun p n => Odd.avg p n (fun U V => read ν z Stack.empty false a U V i j)) =
      Odd.raw ν z a.2 (replicate i (spot 0 a)) [] (replicate j (spot 0 a)) [] P N := by
  have hs := Odd.sample_tags_pair P N (fun p q r s =>
    sampled ν z a.2 (replicate i (spot 0 a)) p q *
    sampled ν z a.2 (replicate j (spot 0 a)) r s)
  simp only [sample_const_mul, sample_mul] at hs
  rw [Odd.raw, Odd.blend]
  simp only [List.nil_append, sampled_table]
  rw [← hs, ← Odd.exterior_div]
  refine Odd.exterior_congr fun p n hp hn => ?_
  simp only [Odd.avg, read_split hν, hp.length_eq, hn.length_eq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Degree
