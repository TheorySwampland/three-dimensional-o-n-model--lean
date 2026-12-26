module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Held
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Mirror

/-! Apply the two-copy reflection estimate with the second copy empty.
Reflect and exchange the signs of the first group to recover the
physical order of the lists in each mixed reading. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian
open Replica.Free (Dose mirrorDose mirrorDose_support)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {ν : State} {i : Fin 3} {k : ℤ} {above : Bool}
  {P N Q R A B : List Dose}

theorem InSet.mirror (hP : InSet (Ring.side i k above) P) :
    InSet (Ring.side i k (!above)) (P.map (mirrorDose i k)) := by
  intro v hv x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
  rw [mirrorDose_support] at hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  have he := hP w hw hy
  cases above <;> simp [Ring.side, axisReflection] at he ⊢ <;> omega

@[simp] theorem one_nil (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) :
    one ν z n i k [] [] [] [] = 1 := by
  simp [one, table_sample, sample, site, siteMoment]

theorem one_mirror_left (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ)
    (P N A B : List Dose) :
    one ν z n i k (N.map (mirrorDose i k)) (P.map (mirrorDose i k)) A B =
      (table ν z n (P ++ A) (N ++ B)).re := by
  simp [one, Function.comp_def]

theorem one_mirror (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (i : Fin 3) (k : ℤ) (P N Q R : List Dose) :
    one ν z n i k (N.map (mirrorDose i k)) (P.map (mirrorDose i k))
      (R.map (mirrorDose i k)) (Q.map (mirrorDose i k)) = one ν z n i k P N Q R := by
  rw [one_mirror_left, table_comm_re, one]
  conv_rhs => rw [← table_mirror_re hν z n i k]
  simp [Function.comp_def]

theorem single_cauchy (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (hP : InSet (Ring.side i k above) P) (hN : InSet (Ring.side i k above) N)
    (hA : InSet (Ring.side i k (!above)) A) (hB : InSet (Ring.side i k (!above)) B) :
    (table ν z n (P ++ A) (N ++ B)).re ^ 2 ≤
      one ν z n i k P N P N * one ν z n i k A B A B := by
  have hs := inner_cauchy hν z n (held_tensor hN.mirror hP.mirror InSet.nil InSet.nil)
    (held_tensor hA hB InSet.nil InSet.nil)
  simp only [inner_tensor hν, one_nil, mul_one] at hs
  rwa [one_mirror hν, one_mirror_left] at hs

/-- The coefficient may have either sign. The two inner terms need
only lie on the same side, and can have different numbers of legs. -/
theorem single_sub_cauchy (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (hP : InSet (Ring.side i k above) P) (hN : InSet (Ring.side i k above) N)
    (hQ : InSet (Ring.side i k above) Q) (hR : InSet (Ring.side i k above) R)
    (hA : InSet (Ring.side i k (!above)) A) (hB : InSet (Ring.side i k (!above)) B) (c : ℝ) :
    ((table ν z n (P ++ A) (N ++ B)).re - c * (table ν z n (Q ++ A) (R ++ B)).re) ^ 2 ≤
      (one ν z n i k P N P N - 2 * c * one ν z n i k P N Q R +
        c^2 * one ν z n i k Q R Q R) * one ν z n i k A B A B := by
  have hu := held_tensor hN.mirror hP.mirror InSet.nil InSet.nil
  have hv := held_tensor hR.mirror hQ.mirror InSet.nil InSet.nil
  have hs := inner_cauchy hν z n (hu.sub (hv.smul c)) (held_tensor hA hB InSet.nil InSet.nil)
  rw [inner_sub_left, inner_smul_left, inner_sub_self hν] at hs
  simp only [inner_smul_left, inner_smul_right, inner_tensor hν, one_nil, mul_one,
    one_mirror hν] at hs
  simpa only [one_mirror_left, sq, mul_assoc] using hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
