module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Reflect

/-!
# Reflection cost of separating the two windows
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open Mesh.Grid (centered)
open Displacement.Posterior (Local)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {a b d l : ℕ} {i : Fin 2} {B : ℝ}

theorem move_cost (hν : IsFreeBoundaryState betaChi ν)
    (hr : r ≤ d) (hs : 8*(r+(d+r)) ≤ s) (hs' : 0 < s) (a b : ℕ) :
    let L := pair ν r (d+r) (2*a) (2*b)
    let S := pair ν r r (2*a) (2*b)
    mirror ν (skew S) s ≤ mirror ν (skew L) s +
      2 * (3*rate*r/s * mirror ν (centered ν L) (s/2)) +
      2 * (3*rate*((d+r:ℕ):ℝ)/s * mirror ν (centered ν S) (s/2)) := by
  intro L S
  have hL : Local (r+(d+r)) L := pair_local ..
  have hS : Local (r+r) S := pair_local ..
  have h₁ := local_skew (local_sub ((hL.translate (offset_mem r)).mono (by omega))
    (hL.mono (by omega : r+(d+r) ≤ s)))
  have h₂ := local_skew (local_sub (hS.mono (by omega : r+r ≤ s))
    ((hS.translate (offset_mem (d+r))).mono (by omega)))
  have h₃ := (local_skew (hL.mono (by omega : r+(d+r) ≤ s))).add h₁
  refine ((push_dominates ν hr (2*a) (2*b)).mirror_le hν s).trans
    ((add_le hν (local_box h₃ ν) (local_box h₂ ν)).trans (add_le_add ?_ ?_))
  · exact (add_le hν (local_box (local_skew (hL.mono (by omega : r+(d+r) ≤ s))) ν)
      (local_box h₁ ν)).trans (add_le_add le_rfl
        (skew_change hν hL hs (by omega) hs' (offset_mem r)))
  · rw [← neg_sub, skew_neg, mirror_neg]
    exact skew_change hν hS (by omega) (by omega) hs' (offset_mem _)

theorem flip_signal (ν : ProbabilityMeasure (SpinConfiguration 2)) (r a : ℕ) (i : Fin 2) :
    flip (signal ν r i a) = signal ν r i a := by
  rw [signal, flip_pow, flip_window]

theorem skew_shift (h : flip X = X) (u : Site) :
    skew (shift u X) = skew (shift u X - X) := by
  simp only [skew, flip_sub, h, sub_sub_sub_cancel_right]

theorem side_cost (hν : IsFreeBoundaryState betaChi ν)
    (hr : 8*r ≤ s) (hl : 8*l ≤ s) (hs : 0 < s) (a : ℕ) (i : Fin 2) :
    mirror ν (skew ((side ν r l i)^(2*a))) s ≤
      2 * (3*rate*l/s * mirror ν (centered ν (signal ν r i a)) (s/2)) := by
  rw [side_power, skew_shift (flip_signal ν r a i)]
  exact skew_change hν (signal_local ..) hr hl hs ((top_mem _).mpr (offset_mem _))

def separated (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :=
  shift (-offset l) (centered ν (signal ν r 0 a)) *
    shift (offset l) (centered ν (signal ν r 1 b))

theorem separated_local (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :
    Local (r+l) (separated ν r l a b) :=
  ((local_center (signal_local ..) _).translate (neg_offset_mem l)).mul
    ((local_center (signal_local ..) _).translate (offset_mem l))

theorem separate_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l a b : ℕ) :
    skew (pair ν r l (2*a) (2*b)) =
      skew (separated ν r l a b) +
      mean ν r 0 a • skew ((side ν r l 1)^(2*b)) +
      mean ν r 1 b • skew ((side ν r l 0)^(2*a)) := by
  rw [pair, side_zero, side_one]
  funext ω
  simp only [skew, separated, centered, flip, shift, Function.comp_apply, mean,
    signal, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem separation_cost (hν : IsFreeBoundaryState betaChi ν) (hr : 1 ≤ r)
    (hs : 8*(r+l) ≤ s) (ha : a ≤ n) (hb : b ≤ n)
    (hX : mirror ν (centered ν (signal ν r 0 a)) (s/2) ≤ B)
    (hY : mirror ν (centered ν (signal ν r 1 b)) (s/2) ≤ B) :
    mirror ν (skew (pair ν r l (2*a) (2*b))) s ≤
      mirror ν (skew (separated ν r l a b)) s +
        fee n 1 * (2 * (3*rate*l/s * B)) + fee n 1 * (2 * (3*rate*l/s * B)) := by
  have hl : r+l ≤ s := by omega
  have hu (i : Fin 2) (k : ℕ) (c : ℝ) :=
    ((local_skew (side_local ν r l k i)).mono hl).smul c
  have h₁ := local_box ((local_skew (separated_local ν r l a b)).mono hl) ν
  have h₂ := local_box (hu 1 b (mean ν r 0 a)) ν
  have h₃ := local_box (hu 0 a (mean ν r 1 b)) ν
  have hc : 0 ≤ 3*rate*l/s := div_nonneg (mul_nonneg (mul_nonneg
    (by norm_num) rate_pos.le) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  rw [separate_eq]
  refine (add_le hν (h₁.add h₂) h₃).trans (add_le_add
    ((add_le hν h₁ h₂).trans (add_le_add le_rfl ?_)) ?_)
  · rw [Shell.mirror_smul]
    exact mul_le_mul ((mean_bound hν hr 0 a).trans (fee_le ha _))
      ((side_cost hν (by omega) (by omega) (by omega) _ _).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hc) zero_le_two))
      (mirror_nonneg ..) (fee_pos n _).le
  · rw [Shell.mirror_smul]
    exact mul_le_mul ((mean_bound hν hr 1 b).trans (fee_le hb _))
      ((side_cost hν (by omega) (by omega) (by omega) _ _).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX hc) zero_le_two))
      (mirror_nonneg ..) (fee_pos n _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
