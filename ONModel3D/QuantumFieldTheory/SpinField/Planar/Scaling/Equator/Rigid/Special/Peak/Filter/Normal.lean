module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Mirror

/-! A small normal central difference forces a small reflection norm.
Move the mirror by two sites at a time, then apply centered decay at
the remote mirror. The number of steps can grow linearly with the width. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Displacement (InBox step step_mem negative_mem axis shift_mean square)
open Shell (mirror mirror_nonneg)
open QFTInfra.LatticeMaximalCorrelation (Normal shift)

variable {ν : Grid.Law} {s : ℝ} {r q : ℕ} {X : Observable}

private theorem shifted (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hq : r ≤ q) {u : Site} (hu : u ∈ box 1) {a : ℕ}
    (ha : r ≤ a) (he : (q:ℤ) + 1 - u 2 = a) :
    mirror ν (shift u X) (q+1) = mirror ν X a := by
  apply (sq_eq_sq₀ (mirror_nonneg ..) (mirror_nonneg ..)).mp
  rw [square hν (hX.move hν hu) (by omega), square hν hX ha, shift_mean hν hX.measurable,
    Normal.reflectedCov_shift axis (Threshold.reflected hν).1 _ _ hX.memLp,
    axis, Normal.axis_ht]
  congr 2
  omega

theorem mirror_step (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hq : r ≤ q) (hs : 0 < s) :
    mirror ν X q ≤ mirror ν X (q+2) + (2/s)*mirror ν (grad s X 2) (q+1) := by
  have h₁ := shifted hν hX hq (step_mem 2) hq (by simp)
  have h₂ := shifted hν hX hq (negative_mem 2) (by omega : r ≤ q+2)
    (by simp; omega)
  have hx := (hX.move hν (step_mem 2)).enlarge (by omega : r+1 ≤ q+1)
  have hy := (hX.move hν (negative_mem 2)).enlarge (by omega : r+1 ≤ q+1)
  have h := Displacement.add_le hν hy (hx.sub hy)
  rw [add_comm (shift _ X) (_ - _), sub_add_cancel, h₁, h₂] at h
  rw [grad_apply, Shell.mirror_smul, abs_of_pos (half_pos hs),
    ← mul_assoc, show 2/s*(s/2) = 1 by field_simp, one_mul]
  exact h

theorem mirror_telescope (hν : IsFreeBoundaryState betaChi ν) (hX : InBox ν r X)
    (hq : r ≤ q) (hs : 0 < s) (k : ℕ) :
    mirror ν X q ≤ mirror ν X (q+2*k) + k * (2/s) * mirror ν (grad s X 2) (q+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hd : InBox ν (r+1) (grad s X 2) := (hX.central hν 2).smul _
    have hm := Displacement.mirror_antitone hν hd (by omega : r+1 ≤ q+1)
      (by omega : q+1 ≤ q+2*k+1)
    have ht := mirror_step hν hX (by omega : r ≤ q+2*k) hs
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
    linarith only [ih, ht, mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2/s)]

private theorem choose_distance {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ C*((1:ℝ)/n)^(1/2:ℝ) ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((C/ε)^2)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (sq_nonneg _) hn
  refine ⟨n,Nat.cast_pos.mp hn',?_⟩
  rw [← Real.sqrt_eq_rpow, ← le_div_iff₀' hC, Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow, div_lt_iff₀ (by positivity)] at hn
  rw [div_pow, div_le_div_iff₀ hn' (by positivity)]
  linarith only [hn]

/-- A uniform bound for all mirrors past a fixed multiple of the wall. -/
theorem mirror_small (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A > (0:ℝ), ∀ s : ℝ, 2 ≤ s → ∀ X, Reading ν (s/2) X →
      ∀ q : ℕ, 9*⌊s⌋₊ ≤ q →
        mirror ν X q ≤ ε * prediction X ⌊s⌋₊ + A * m s (grad s X) := by
  obtain ⟨C,hC,hc⟩ := Gap.Free.Reading.Cluster.mirror_decay hν ht
  obtain ⟨D,hD,hd⟩ := Shell.mirror_bound_of_twist hν ht
  obtain ⟨n,hn,hsmall⟩ := choose_distance hC hε
  refine ⟨2*n*D, by positivity, fun s hs X hX q hq => ?_⟩
  let r := ⌊s⌋₊
  have hs' : 0 < s := by linarith only [hs]
  have hr : 1 ≤ r := Nat.le_floor (by norm_num; linarith only [hs])
  have hr' : (r:ℝ) ≤ s := Nat.floor_le hs'.le
  have hx := hX.mono (show s/2 ≤ s by linarith only [hs])
  have hY := (hX.grad hν (by positivity) s 2).mono (show s/2+1 ≤ s by linarith only [hs])
  have hm := hc r (q+2*(n*r)) hr (by omega) X hx.bounded hx.support
  have hz : Grid.centered ν X = X := by
    funext σ
    simp only [Grid.centered, hX.mean_zero, sub_zero]
  rw [hz] at hm
  have hq' : 0 < (q:ℝ)+2*(n:ℝ)*r := by positivity
  have hratio : (r:ℝ) / (q+2*(n*r):ℕ) ≤ 1/(n:ℝ) := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hq', Nat.cast_nonneg (α := ℝ) q]
  refine (mirror_telescope hν hx.inBox (by omega : r ≤ q) hs' (n*r)).trans (add_le_add
    (hm.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hratio (by norm_num : (0:ℝ) ≤ 1/2)) hC.le).trans hsmall)
        (prediction_nonneg ..))) ?_)
  have hg := hd r hr _ hY.bounded.1 hY.inBox.memLp hY.support (q+1) (by omega)
  have ha : ((n*r:ℕ):ℝ) * (2/s) ≤ 2*n := by
    rw [Nat.cast_mul, ← mul_div_assoc, div_le_iff₀ hs']
    nlinarith only [mul_le_mul_of_nonneg_left hr' (Nat.cast_nonneg n)]
  exact (mul_le_mul ha (hg.trans (mul_le_mul_of_nonneg_left
    (prediction_le_m _ _ _) hD.le)) (mirror_nonneg ..) (by positivity)).trans_eq
      (mul_assoc _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
