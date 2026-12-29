module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Profiles

/-! A tube about a shortened strip sees a single face of the cube.
Every shell site it sees off the current strip has survived any
previous deletions of strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

open Stiffness.Geometry (dist_le_iff)

variable {x y : Site} {p : Line}

private theorem same_sign {z a : ℤ} (h : |z-a| < |a|) :
    abs (|z|-|a|) = |z-a| := by
  rw [abs_lt] at h
  by_cases ha : 0 ≤ a
  · rw [abs_of_nonneg ha] at h ⊢
    rw [abs_of_nonneg (show 0 ≤ z by omega)]
  rw [abs_of_neg (lt_of_not_ge ha)] at h ⊢
  rw [abs_of_neg (show z < 0 by omega),show -z - -a = -(z-a) by omega,abs_neg]

private theorem middle_gap {z a : ℤ} (h : 2*(v:ℤ) < |a|)
    (hd : |z-a| ≤ v) : (v:ℤ) < |z| := by
  have h₁ := abs_abs_sub_abs_le_abs_sub z a
  have h₂ := abs_le.mp (h₁.trans hd)
  omega

theorem Strip.tube (hy : Strip n w v p y) (hv : 2*v < n) (hw : 4*w ≤ v)
    (hx : x ∈ surface n) (hd : dist x y ≤ v) :
    x p.1.val.1 = signed p.2.1 (4*(n:ℤ)) ∧
      (Clear n w x ∨ |x p.1.val.2 - signed p.2.2 (3*(n:ℤ))| ≤ 4*(w:ℤ)) := by
  let i := p.1.val.1
  let k := p.1.val.2
  let b := signed p.2.2 (3*(n:ℤ))
  have hb : |b| = 3*(n:ℤ) := signed_abs _ (by omega)
  have ht (j) := dist_le_iff.mp hd j
  have hu (j) := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (x j) (y j)).trans (ht j))
  have h₁ : |x k - b| ≤ 2*(v:ℤ) := by
    have h₂ : |y k - b| ≤ 4*(w:ℤ) := hy.2.1
    have h₃ := abs_le.mp h₂
    have h₄ := abs_le.mp (ht k)
    rw [abs_le]
    omega
  have h₂ : |x k| < 4*(n:ℤ) := by
    have := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (x k) b).trans h₁)
    omega
  have h₃ : |x i| = 4*(n:ℤ) := by
    obtain ⟨j,hj⟩ := (on_surface hx).2
    by_cases hji : j = i
    · exact hji ▸ hj
    have hjk : j ≠ k := by
      intro h
      rw [h] at hj
      exact h₂.ne hj
    have := (hy.2.2 j hji hjk).1
    have := hu j
    omega
  have h₄ : |y i| = 4*(n:ℤ) := by
    rw [show y i = _ from hy.1,signed_abs _ (by omega)]
  have he : x i = y i := by
    have hh := same_sign (z := x i) (a := y i) ((ht i).trans_lt (by omega))
    rw [h₃,h₄,sub_self,abs_zero] at hh
    exact sub_eq_zero.mp (abs_eq_zero.mp hh.symm)
  refine ⟨he.trans hy.1,or_iff_not_imp_right.mpr fun h => ?_⟩
  intro j
  by_cases hji : j = i
  · rw [hji,h₃,abs_of_nonneg (by omega)]
    omega
  by_cases hjk : j = k
  · have hh := same_sign (z := x k) (a := b) (h₁.trans_lt (by omega))
    rw [hb] at hh
    rw [hjk,hh]
    exact lt_of_not_ge h
  have hh := (hy.2.2 j hji hjk).2
  have hl : abs ((|x j|-3*(n:ℤ)) - (|y j|-3*(n:ℤ))) ≤ v := by
    rw [sub_sub_sub_cancel_right]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans (ht j)
  exact lt_of_le_of_lt (by omega : 4*(w:ℤ) ≤ v) (middle_gap hh hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
