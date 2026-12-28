module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Parallel.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Mirror

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active

open Collision Collision.Cloud
open Replica.Free (Dose mirrorDose)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Collision.Lower (cross wall)

variable {ν : State} {i : Fin 3} {k : ℤ} {above : Bool}
  {P N Q R A B : List Dose}

theorem site_mirror (hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (p q : List Site) :
    site ν z n (p.map (axisReflection i k)) (q.map (axisReflection i k)) = site ν z n p q := by
  have hz : siteMoment ν [] [] = 1 := by simp [siteMoment]
  simp only [site, List.length_map]
  congr 1
  simpa [mirrorLegs_legs, Odd.physical_zero hν, tags_legs, hz] using
    Active.physical_mirror hν i k 0 (legs true p) (legs true q)

theorem table_mirror_re (hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (P N : List Dose) :
    (table ν z n (P.map (mirrorDose i k)) (N.map (mirrorDose i k))).re =
      (table ν z n P N).re := by
  simp only [table_sample, sample_mirrorDose, site_mirror hν]


theorem one_mirror (hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (P N Q R : List Dose) :
    one ν z n i k (N.map (mirrorDose i k)) (P.map (mirrorDose i k))
      (R.map (mirrorDose i k)) (Q.map (mirrorDose i k)) = one ν z n i k P N Q R := by
  rw [one_mirror_left, table_comm_re, one]
  conv_rhs => rw [← table_mirror_re hν z n i k]
  simp [Function.comp_def]

theorem single_cauchy (hν : Active ν) (z : UnitFn) (n : ℕ)
    (hP : InSet (Ring.side i k above) P) (hN : InSet (Ring.side i k above) N)
    (hA : InSet (Ring.side i k (!above)) A) (hB : InSet (Ring.side i k (!above)) B) :
    (table ν z n (P ++ A) (N ++ B)).re ^ 2 ≤
      one ν z n i k P N P N * one ν z n i k A B A B := by
  have hs := Active.inner_cauchy hν z n (held_tensor hN.mirror hP.mirror InSet.nil InSet.nil)
    (held_tensor hA hB InSet.nil InSet.nil)
  simp only [Active.inner_tensor hν, one_nil, mul_one] at hs
  rwa [one_mirror hν, one_mirror_left] at hs

/-- The coefficient may have either sign. The two inner terms need
only lie on the same side, and can have different numbers of legs. -/
theorem single_sub_cauchy (hν : Active ν) (z : UnitFn) (n : ℕ)
    (hP : InSet (Ring.side i k above) P) (hN : InSet (Ring.side i k above) N)
    (hQ : InSet (Ring.side i k above) Q) (hR : InSet (Ring.side i k above) R)
    (hA : InSet (Ring.side i k (!above)) A) (hB : InSet (Ring.side i k (!above)) B) (c : ℝ) :
    ((table ν z n (P ++ A) (N ++ B)).re - c * (table ν z n (Q ++ A) (R ++ B)).re) ^ 2 ≤
      (one ν z n i k P N P N - 2 * c * one ν z n i k P N Q R +
        c^2 * one ν z n i k Q R Q R) * one ν z n i k A B A B := by
  have hu := held_tensor hN.mirror hP.mirror InSet.nil InSet.nil
  have hv := held_tensor hR.mirror hQ.mirror InSet.nil InSet.nil
  have hs := Active.inner_cauchy hν z n (hu.sub (hv.smul c)) (held_tensor hA hB InSet.nil InSet.nil)
  rw [inner_sub_left, inner_smul_left, Active.inner_sub_self hν] at hs
  simp only [inner_smul_left, inner_smul_right, Active.inner_tensor hν, one_nil, mul_one,
    one_mirror hν] at hs
  simpa only [one_mirror_left, sq, mul_assoc] using hs


theorem one_comm {ν : State} (hν : Active ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (P N A B : List Dose) :
    one ν z n i k P N A B = one ν z n i k A B P N := by
  rw [one, one, ← Active.table_mirror_re hν z n i k, Cloud.table_comm_re]
  simp [Function.comp_def]
  rw [Cloud.table_perm ν z n List.perm_append_comm List.perm_append_comm]


theorem cross_comm_at (hν : Active ν) (z : UnitFn)
    (c : ℝ) (a : Stage) (u v : Dose) :
    cross ν z c a u v = cross ν z c a v u :=
  one_comm hν z a.2 0 ((wall c).height a.2) [spot 0 a, spot 0 a] [u] [spot 0 a, spot 0 a] [v]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
