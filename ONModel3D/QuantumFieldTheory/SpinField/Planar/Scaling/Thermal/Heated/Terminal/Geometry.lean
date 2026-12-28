module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Width
import Mathlib.Tactic.Abel

/-! Contract the entire local table about one of its members. All
configurations stay in the original ball, and both raw columns at
the contracted placement qualify for the same short-distance test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Heat Origin Set
open QFTInfra.Foundation (Config Point)

variable {N : ℕ} {s r d R : ℝ} {x : Table N s} {i : Fin (2*x.n)}

def span (N : ℕ) : ℝ := 16 * ((N:ℝ)+2)

theorem one_le_span (N : ℕ) : 1 ≤ span N := by
  unfold span
  linarith only [Nat.cast_nonneg (α := ℝ) N]

theorem inside (hx : ∀ j, ‖x.x j‖ ≤ N+2) (i : Fin (2*x.n)) (hr : r ∈ Ioc (0:ℝ) 1)
    (j : Fin (2*x.n)) : ‖inward x.x (x.x i) r j‖ ≤ N+2 := by
  have he : inward x.x (x.x i) r j = (1-r) • x.x i + r • x.x j := by
    rw [inward,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hr.2),Real.norm_of_nonneg hr.1.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left (hx j) hr.1.le)).trans_eq (by ring)

def shrink (x : Table N s) (i : Fin (2*x.n)) (hs : 1 ≤ s) (hr : 0 < r)
    (hsep : ∀ j k, j ≠ k → d ≤ dist (x.x j) (x.x k))
    (hcut : s ^ (-(N:ℝ)) ≤ r * d) : Table N s where
  n := x.n
  size := x.size
  x := inward x.x (x.x i) r
  d := fun _ => s ^ (-(N:ℝ))
  factors := ⟨fun _ => ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _,
    Real.rpow_le_one_of_one_le_of_nonpos hs (neg_nonpos.mpr (Nat.cast_nonneg _))⟩,
    fun j k hjk => hcut.trans ((mul_le_mul_of_nonneg_left (hsep j k hjk) hr.le).trans_eq
      (distance x.x (x.x i) hr.le j k).symm)⟩
  cutoff := fun _ => le_rfl
  left := x.left
  right := x.right
  first := x.first
  second := x.second
  gap := x.gap

theorem placement (hs : 1 ≤ s) (hf : Far N s) (hR : R ≤ margin N * s)
    (hr : r ∈ Ioc (0:ℝ) 1) (hw : span N * r ≤ 1)
    (hx : ∀ j, ‖x.x j‖ ≤ N+2) (i : Fin (2*x.n))
    (hsep : ∀ j k, j ≠ k → d ≤ dist (x.x j) (x.x k))
    (hcut : s ^ (-(N:ℝ)) ≤ r * d) :
    Fits (shrink x i hs hr.1 hsep hcut) Finset.univ i 0 (span N * r) R := by
  let y := shrink x i hs hr.1 hsep hcut
  have hw' := mul_pos (zero_lt_one.trans_le (one_le_span N)) hr.1
  have hn : 2 ≤ 2*x.n := by have := i.isLt; omega
  have hgap : R * (2^0 * (span N*r)) ^ (1/4:ℝ) ≤ margin N * s := by
    rw [pow_zero,one_mul]
    refine (mul_le_mul_of_nonneg_right hR (by positivity)).trans
      (mul_le_of_le_one_right (mul_nonneg (margin_pos N).le (zero_le_one.trans hs))
        (Real.rpow_le_one hw'.le hw (by norm_num)))
  have hz : ‖y.x i‖ ≤ N+3 := (inside hx i hr i).trans (by linarith)
  refine ⟨Finset.mem_univ _,?_,hw',fun j _ => ?_,fun j _ k _ hjk => ?_,
    fun j hj => (hj (Finset.mem_univ j)).elim,hgap.trans (hf.dist hz y.first.1),
    hgap.trans (hf.dist hz y.second.1)⟩
  · refine ⟨⟨0,show 0 < 2*x.n by omega⟩,Finset.mem_univ _,⟨1,show 1 < 2*x.n by omega⟩,Finset.mem_univ _,?_⟩
    exact fun he => Nat.zero_ne_one (congrArg Fin.val he)
  · change Fin (2*x.n) at j
    change dist (inward x.x (x.x i) r i) (inward x.x (x.x i) r j) ≤ _
    rw [distance x.x _ hr.1.le,dist_eq_norm]
    have hm := (norm_sub_le (x.x i) (x.x j)).trans (add_le_add (hx i) (hx j))
    refine (mul_le_mul_of_nonneg_left hm hr.1.le).trans_eq ?_
    unfold span
    ring
  exact (mul_le_of_le_one_right (Real.rpow_nonneg (zero_le_one.trans hs) _) hw).trans
    (y.factors.lower j k hjk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
