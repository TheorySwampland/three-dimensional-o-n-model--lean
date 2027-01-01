module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Whole

/-! Enclose an arbitrary translated shell with exponentially bounded radius in the same ancestor cube for every cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}

def capacity (B m : ℕ) := B * width m + B + 8
def radius (B m j : ℕ) := ⌈exp ((capacity B m:ℝ) * (1+j:ℝ))⌉₊
def small (j : ℕ) := ⌈(1+(j:ℝ))^2⌉₊

theorem capacity_pos (B m : ℕ) : 1 ≤ capacity B m := by unfold capacity; omega

theorem width_le (ht : t+1 ≤ B*j) :
    (width (extent m t):ℝ) ≤ exp ((B*(width m:ℝ))*j) := by
  rw [width_extent,Nat.cast_pow]
  have he : (width m:ℝ) ≤ exp (width m) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← exp_natCast_mul,exp_le_exp]
  have h : ((t+1:ℕ):ℝ) ≤ B*(j:ℝ) := by exact_mod_cast ht
  exact (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring)

theorem room (B m j : ℕ) :
    8 * exp (((B:ℝ)*width m+B)*j) ≤ (radius B m j:ℝ) := by
  have hi : (8:ℝ) ≤ exp 8 := by linarith only [add_one_le_exp 8]
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans (le_trans ?_ (Nat.le_ceil _))
  rw [← exp_add,exp_le_exp,capacity]
  push_cast
  nlinarith only [Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) j,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) B) (Nat.cast_nonneg (α := ℝ) (width m))]

theorem inside (B m j : ℕ) : Probe.size B j ≤ 2*radius B m j := by
  have hh := room B m j
  refine Nat.ceil_le.mpr ?_
  have h : exp ((B:ℝ)*j) ≤ exp (((B:ℝ)*width m+B)*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (Nat.cast_nonneg _))
  push_cast
  linarith only [h,hh,exp_pos ((B:ℝ)*j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
