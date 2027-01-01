module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Charge

/-! Bookkeeping for fixed exponential costs at the actual moving depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


variable {f g : ℕ → ℝ}

def growth (d j : ℕ) := (base j ^ d)⁻¹

theorem growth_eq (d j : ℕ) : growth d j = exp ((d:ℝ)*j) := by
  rw [growth,base_pow,neg_mul,exp_neg,inv_inv]

theorem growth_mono {d e : ℕ} (h : d ≤ e) (j : ℕ) : growth d j ≤ growth e j := by
  rw [growth_eq,growth_eq,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem growth_one (d j : ℕ) : 1 ≤ growth d j := by
  rw [growth_eq,one_le_exp_iff]
  positivity

theorem growth_mul (d e j : ℕ) : growth (d+e) j = growth d j * growth e j := by
  rw [growth_eq,growth_eq,growth_eq,Nat.cast_add,add_mul,exp_add]

theorem twice (j : ℕ) (h : 1 ≤ j) : 2 ≤ growth 1 j := by
  rw [growth_eq,Nat.cast_one,one_mul]
  have hj : (1:ℝ) ≤ j := by exact_mod_cast h
  linarith only [hj,add_one_le_exp (j:ℝ)]

structure Grows (f : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ f j
  bound : ∃ d : ℕ, ∀ᶠ j in atTop, f j ≤ growth d j

namespace Grows

theorem const (h : 0 ≤ C) : Grows (fun _ => C) := by
  obtain ⟨d,hd⟩ := exists_nat_gt C
  refine ⟨fun _ => h,d,?_⟩
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [growth_eq]
  have hn : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  exact hd.le.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hn).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))

theorem add (hf : Grows f) (hg : Grows g) : Grows (fun j => f j+g j) := by
  obtain ⟨d,hd⟩ := hf.bound
  obtain ⟨e,he⟩ := hg.bound
  refine ⟨fun j => add_nonneg (hf.nonneg j) (hg.nonneg j),1+max d e,?_⟩
  filter_upwards [hd,he,eventually_ge_atTop 1] with j hj hj' hu
  rw [growth_mul]
  refine (add_le_add (hj.trans (growth_mono (le_max_left d e) j))
    (hj'.trans (growth_mono (le_max_right d e) j))).trans ?_
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_right (twice j hu) (zero_le_one.trans (growth_one ..))

theorem mul (hf : Grows f) (hg : Grows g) : Grows (fun j => f j*g j) := by
  obtain ⟨d,hd⟩ := hf.bound
  obtain ⟨e,he⟩ := hg.bound
  refine ⟨fun j => mul_nonneg (hf.nonneg j) (hg.nonneg j),d+e,?_⟩
  filter_upwards [hd,he] with j hj hj'
  rw [growth_mul]
  exact mul_le_mul hj hj' (hg.nonneg j) (zero_le_one.trans (growth_one ..))

theorem pow (hf : Grows f) (n : ℕ) : Grows (fun j => f j^n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const zero_le_one)
  | succ n ih => simpa only [pow_succ] using ih.mul hf

end Grows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
