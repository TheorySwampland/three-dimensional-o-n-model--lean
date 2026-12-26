module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Expand
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Blend.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push

/-! At the empty stack the two copies separate. Assigning the exterior
windows to the copies before drawing their sites gives the same table
as assigning the sites after drawing, with both word lengths preserved. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open NonGaussian
open Replica (tags)
open Replica.Free (Dose Legs)
open Collision.Ring (Stack factor)
open Terminal (tags_append)
open Cloud (atom site table_sample sample_append sample_map_atom sample_mul sample_const_mul)

theorem raw_atom (ν : State) (z : UnitFn) (n : ℕ) (A B C D : List Site) (P N : List Dose) :
    raw ν z n (A.map atom) (B.map atom) (C.map atom) (D.map atom) P N =
      exterior P N (fun p q => blend (site ν z n) A B C D p q) := by
  have hs := sample_tags_pair P N (fun a b c d =>
    site ν z n (A ++ a) (B ++ b) * site ν z n (C ++ c) (D ++ d))
  simp only [sample_const_mul, sample_mul] at hs
  rw [raw, blend]
  simp only [table_sample, sample_append, sample_map_atom]
  rw [← hs, ← exterior_div]
  exact exterior_congr fun p q hp hq => by rw [blend, ← hp.length_eq, ← hq.length_eq]

variable {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
  (Γ : Ring.Gauge) (Δ B : ℝ) (P N : List Dose)

include hν

theorem folded_empty_at (X Y : Legs) :
    exterior P N (fun p q => foldedAt Stack.empty ν z n Γ B p q X Y) =
      raw ν z n ((tags true X).map atom) ((tags true Y).map atom)
        ((tags false X).map atom) ((tags false Y).map atom) P N / normalAt Γ B N.length := by
  rw [raw_atom, ← exterior_div]
  refine exterior_congr fun p q _ hq => ?_
  simp only [foldedAt, avg, Stack.read_empty hν, tags_append, blend, hq.length_eq]

theorem averageSingle_empty_at (p : Site) :
    averageSingleAt Stack.empty ν z n Γ B P N p =
      raw ν z n [atom p] [] [] [] P N / normalAt Γ B N.length :=
  folded_empty_at hν z n Γ B P N [(true,p)] []

theorem averageTriple_empty_at (u : ℝ) (p q v : Site) :
    averageTripleAt Stack.empty ν z n Γ B P N u p q v =
      raw ν z n [atom p, atom q] [atom v] [] [] P N / normalAt Γ B N.length / Γ.rate u := by
  simp only [averageTripleAt, tripleAt, exterior_div, folded_empty_at hν]
  rfl

theorem folded_empty (X Y : Legs) :
    exterior P N (fun p q => folded Stack.empty ν z n Δ B p q X Y) =
      raw ν z n ((tags true X).map atom) ((tags true Y).map atom)
        ((tags false X).map atom) ((tags false Y).map atom) P N / normal Δ B N.length :=
  folded_empty_at hν z n (Ring.homogeneous Δ) B P N X Y

theorem averageSingle_empty (p : Site) :
    averageSingle Stack.empty ν z n Δ B P N p =
      raw ν z n [atom p] [] [] [] P N / normal Δ B N.length :=
  averageSingle_empty_at hν z n (Ring.homogeneous Δ) B P N p

theorem averageTriple_empty (u : ℝ) (p q v : Site) :
    averageTriple Stack.empty ν z n Δ B P N u p q v =
      raw ν z n [atom p, atom q] [atom v] [] [] P N / normal Δ B N.length / factor Δ u :=
  averageTriple_empty_at hν z n (Ring.homogeneous Δ) B P N u p q v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
