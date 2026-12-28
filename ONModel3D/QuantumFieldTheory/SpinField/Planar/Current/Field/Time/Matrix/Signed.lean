module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Wick.Variation
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Oblique.Update
import Mathlib.Tactic.Ring

/-! A signed transverse perturbation. The list of vertices may have
repetitions and the real coefficients can have either sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Matrix

open StatisticalMechanics FixedCenter Four
open Finset
open scoped InnerProductSpace

variable {V T : Type} [Fintype V] [Fintype T] [DecidableEq V] {N : ℕ+}
    {J : V → V → ℝ} {h : V → SpinSpace N} {b : Fin N}
    {L : ((V → SpinSpace N) → ℝ) → ℝ}

omit [DecidableEq V] in
private theorem linear (hL : Wick.Lens L) (b : Fin N) (p : T → V) (d : T → ℝ) :
    L (fun y => ∑ a, d a * y (p a) b) =
      ∑ a, d a * L (fun y => y (p a) b) := by
  have hc (a) := (Pair.smooth (p a) b).continuous
  exact (hL.sum univ (fun a => (hc a).const_mul (d a))).trans
    (sum_congr rfl fun a _ => hL.scale (d a) (hc a))

omit [DecidableEq V] in
private theorem square (hL : Wick.Lens L) (b : Fin N) (p : T → V) (d : T → ℝ) :
    L (fun y => (∑ a, d a * y (p a) b) ^ 2) =
      ∑ a, ∑ c, d a * d c * L (fun y => y (p a) b * y (p c) b) := by
  let u (a c : T) (y : V → SpinSpace N) := y (p a) b * y (p c) b
  let v (a c : T) (y : V → SpinSpace N) := d a * d c * u a c y
  have hu (a c) : Continuous (u a c) :=
    (Pair.smooth (p a) b).continuous.mul (Pair.smooth (p c) b).continuous
  have hv (a c) : Continuous (v a c) := (hu a c).const_mul _
  have he : (fun y : V → SpinSpace N => (∑ a, d a * y (p a) b) ^ 2) =
      fun y => ∑ a, ∑ c, v a c y := by
    funext y
    rw [sq,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by unfold v u; ring
  rw [he]
  refine (hL.sum univ (fun a => continuous_finsetSum univ fun c _ => hv a c)).trans ?_
  exact sum_congr rfl fun a _ => (hL.sum univ (hv a)).trans
    (sum_congr rfl fun c _ => hL.scale _ (hu a c))

private theorem admissible (b : Fin N) (p : T → V) (d : T → ℝ) (t : ℝ) :
    Wick.Admissible (Wick.tilt 1 (fun y : V → SpinSpace N => ∑ a, d a * y (p a) b) 0 t) := by
  let z (a : T) : SpinSpace N := EuclideanSpace.single b (t*d a)
  refine ⟨1,0,Oblique.collect p z,fun _ => _root_.Matrix.PosSemidef.zero,fun y => ?_⟩
  rw [Oblique.inner_collect]
  simp [Wick.tilt,Wick.weight,Gaussian.damp,Gaussian.cost,z,
    EuclideanSpace.inner_single_left,Finset.mul_sum,mul_assoc]

omit [Fintype V] in
private theorem flat (b : Fin N) : Pair.Flat b (1 : (V → SpinSpace N) → ℝ) :=
  Pair.flat_of_eq fun _ _ _ => rfl

variable (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (hz : ∀ i, h i b = 0)

include hJ hz in
private theorem one (i x : V) :
    Wick.first J h b (Pi.single i 1) (fun y => y x b) =
      Wick.through J h 1 x i 1 := by
  rw [Wick.first_eq (Pair.smooth x b).continuous]
  simpa [Pi.single_apply,ite_mul] using
    (Pair.two hJ (f := 1) contDiff_const (flat b) hz x i 1)

include hJ hz in
private theorem two (i x y : V) :
    Wick.defect J h b (Pi.single i 1) (fun u => u x b * u y b) =
      2 * Bridge.M J h 1 b (Pi.single i 1) x y := by
  simpa only [Pi.one_apply,one_mul] using
    Wick.defect_pair hJ (f := 1) contDiff_const (flat b) hz (Pi.single i 1) x y

include hJ hJ0 hz in
theorem signed (i : V) (p : T → V) (d : T → ℝ) :
    Wick.mass J h 1 1 *
        (∑ a, ∑ c, d a * d c * Bridge.M J h 1 b (Pi.single i 1) (p a) (p c)) ≤
      (∑ a, d a * Wick.through J h 1 (p a) i 1) ^ 2 := by
  have hw (j : V) : 0 ≤ (Pi.single i 1 : V → ℝ) j := by
    rw [Pi.single_apply]
    split <;> simp
  have hD : Continuous (fun y : V → SpinSpace N => ∑ a, d a * y (p a) b) :=
    continuous_finsetSum _ fun a _ => (Pair.smooth (p a) b).continuous.const_mul _
  have hq := Wick.quadratic hJ hJ0 (f := 1) contDiff_const (fun _ => one_pos)
    (flat b) hz hw hD (R := 0) continuous_const (admissible b p d)
  simp only [Pi.one_apply,Pi.zero_apply,sub_zero,one_mul] at hq
  rw [linear (Wick.first_lens b (Pi.single i 1)) b p d,
    square (Wick.defect_lens hJ0 b (Pi.single i 1)) b p d] at hq
  simp only [one hJ hz,two hJ hz,mul_left_comm (d _ * d _) 2,← mul_sum] at hq
  rw [mul_left_comm] at hq
  exact le_of_mul_le_mul_left hq (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Matrix
