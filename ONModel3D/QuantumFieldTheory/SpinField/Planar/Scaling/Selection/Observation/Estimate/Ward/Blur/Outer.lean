module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur.Mean

/-! # Strict outer support of the averaged lattice potentials -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples Probe blur blur_delta blur_sub blur_sum blur_eq)
open Discrete.Cover (Law Layout Plateau box_le horizon wordRadius pairRadius Sizes FixedRadius)
open Speed (spacing error)
open Discrete (Raw)
open Tail (points nodes pairWeight scale)
open Contact (width width_bounds)

variable {ν : Law} {D : Finset Site} {p : RealTest} {i : Separate.Test}
    {n q m M r H : ℕ} {x : Fin n → Site} {a s : Spacing} {h ξ σ t : ℝ}

open Construction.Displacement (add_mem negative_mem step_mem)

variable {R : ℕ} {z y : Site}

theorem outside (hm : 2*m ≤ R) (hR : 8 ≤ R) (ho : 8*R ≤ M)
    (hh : H ≤ R) (hx : z ∈ box (M/4)) (hy : y ∉ box (M-3)) (w : Site) (hw : w ∈ box m) :
    y + w - z ∉ box (2*(H+2)) := by
  have hd : 2*(H+2) + M/4 + m ≤ M-3 := by omega
  intro hz
  have hs := Construction.Displacement.add_mem hz hx
  have he : -w ∈ box m := by simpa only [mem_box_norm,norm_neg] using hw
  have ht := Construction.Displacement.add_mem hs he
  rw [sub_add_cancel,add_neg_cancel_right] at ht
  exact hy (box_le hd ht)

theorem potential_zero (a : Spacing) (p : Layout m H M x) (hr : 3*r ≤ m)
    (k : Fin n) (i j : Fin 3) (hy : y ∉ box (M-3)) :
    triple r (potential a H (x k) i j) y = 0 := by
  refine triple_eq hr fun z hz => ?_
  have h := outside (by have := p.room; omega : 2*m ≤ H) p.wide p.outer
    le_rfl (p.center k) hy z hz
  rw [potential,Contact.flux,Contact.cut_zero (by omega : 0 < H+2) h,zero_mul,mul_zero]

theorem joint_zero {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) M x)
    (ho : 8 * wordRadius a h ≤ M) (hr : 3*r ≤ m) (i j : Fin 3) (hy : y ∉ box (M-3)) :
    triple r (jointPotential a h x i j) y = 0 := by
  refine triple_eq hr fun z hz => ?_
  let H := pairRadius a h x
  let R := wordRadius a h
  have hh : H ≤ R := min_le_left ..
  have hR : 8 ≤ R := p.wide.trans hh
  have hm : 2*m ≤ R := (Nat.le_add_right _ 2).trans (p.room.trans hh)
  have hu (k) := outside hm hR ho hh (p.center k) hy z hz
  rw [jointPotential,pairPotential]
  split
  · have he := outside hm hR ho le_rfl (p.center 0) hy z hz
    change potential a R (x 0) i j (y+z) +
      ∑ k, potential a H (x k-x 0) i j (y+z-x 0) = 0
    rw [potential,Contact.flux,Contact.cut_zero (by omega : 0 < R+2) he,
      zero_mul,mul_zero,zero_add]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [potential,Contact.flux,sub_sub_sub_cancel_right,
      Contact.cut_zero (by omega : 0 < H+2) (hu k),zero_mul,mul_zero]
  change ∑ k, potential a H (x k) i j (y+z) = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [potential,Contact.flux,Contact.cut_zero (by omega : 0 < H+2) (hu k),zero_mul,mul_zero]

theorem curl_zero (A : Difference.Tensor) (hM : 3 ≤ M)
    (ha : ∀ i j z, z ∉ box (M-3) → A i j z = 0)
    (hy : y ∉ box (M-2)) (i : Fin 3) : curl A i y = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have hb : M-3+1 ≤ M-2 := by omega
  have hp : y + axisStep j ∉ box (M-3) := fun he =>
    hy (box_le hb (by simpa only [add_neg_cancel_right] using add_mem he (negative_mem j)))
  have hm : y - axisStep j ∉ box (M-3) := fun he =>
    hy (box_le hb (by simpa only [sub_add_cancel] using add_mem he (step_mem j)))
  have hz (i k) : delta j (A i k) y = 0 :=
    sub_eq_zero.mpr ((ha i k _ hp).trans (ha i k _ hm).symm)
  rw [hz,hz,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Blur
end
