module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Kernel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Sum

/-! The exterior part of the two-charge meeting cost. The cutoff is
chosen in the full lattice after fixing the box and the field. Beyond
it just one unweighted transverse row is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian StatisticalMechanics
open Charge.Tail (radius radius_le)
open PhaseDiagram.Decay.Far (box_radial)

variable {h C : ℝ} {s : ℕ}

/-- The second factor after dropping the minimum in the off-diagonal
crossing cost. -/
def profile (h : ℝ) (x : Site) : ℝ :=
  sine h x + 2 * harmonic h / magnet h * mixed h x

def exterior (s : ℕ) (h : ℝ) (x : Site) : ℝ :=
  if x ∈ box s then 0 else sine h x * profile h x

theorem sine_le_profile (hh : 0 < h) (x : Site) : sine h x ≤ profile h x := by
  have hu := harmonic_pos hh
  have hm := magnet_pos hh
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) ((row_bounds hh x).1.trans (row_bounds hh x).2.1))

theorem exterior_nonneg (hh : 0 < h) (s : ℕ) (x : Site) : 0 ≤ exterior s h x := by
  have hl := (sine_bounds hh x).1
  unfold exterior
  split_ifs
  · exact le_rfl
  exact mul_nonneg hl (hl.trans (sine_le_profile hh x))

private theorem cut_inner (hh : 0 < h)
    (hp : ∀ x ∉ box s, profile h x ≤ C * harmonic h ^ 2 * s / (1 + radius x : ℝ))
    (r : ℕ) :
    ∑ x ∈ box r, exterior s h x ≤ 26 * ((r:ℝ) + 1) * (C * harmonic h ^ 2 * s)^2 := by
  let g (n : ℕ) := (C * harmonic h ^ 2 * s / (1 + (n:ℝ))) ^ 2
  have hg (n : ℕ) : (1 + (n:ℝ)) ^ 2 * g n = (C * harmonic h ^ 2 * s)^2 := by
    unfold g
    rw [div_pow,mul_div_cancel₀ _ (by positivity)]
  have ht := box_radial (g := g) (fun _ => sq_nonneg _) r
  simp only [hg,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at ht
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (ht.trans_eq (by ring))
  rw [exterior]
  split_ifs with hx
  · exact sq_nonneg _
  have hl := (sine_bounds hh x).1
  have hb := sine_le_profile hh x
  exact (mul_le_mul_of_nonneg_right hb (hl.trans hb)).trans
    (by rw [← sq]; exact pow_le_pow_left₀ (hl.trans hb) (hp x hx) _)

private theorem cut_sum (hh : 0 < h) (hs : 1 ≤ s) (hw : work s h ≤ 1)
    (hC : 0 < C)
    (hp : ∀ x ∉ box s, profile h x ≤ C * harmonic h ^ 2 * s / (1 + radius x : ℝ))
    (F : Finset Site) :
    ∑ x ∈ F, exterior s h x ≤
      52 * (s / Real.sqrt (work s h)) * (C * harmonic h ^ 2 * s) ^ 2 +
      C * harmonic h ^ 2 * Real.sqrt (work s h) * ∑' x, sine h x := by
  let t := Real.sqrt (work s h)
  let r := ⌊(s:ℝ) / t⌋₊
  have ht : 0 < t := Real.sqrt_pos.mpr (work_pos hs hh)
  have ht' : t ≤ 1 := Real.sqrt_le_one.mpr hw
  have ht₁ : 1 ≤ (s:ℝ) / t :=
    (one_le_div ht).mpr (ht'.trans (by exact_mod_cast hs))
  rw [← Finset.sum_filter_add_sum_filter_not F (· ∈ box r)]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hx => (Finset.mem_filter.mp hx).2) (fun x _ _ => exterior_nonneg hh s x)).trans
      ((cut_inner hh hp r).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
    have hr : (r:ℝ) ≤ s / t := Nat.floor_le (by positivity)
    change 26 * ((r:ℝ) + 1) ≤ 52 * (s / t)
    linarith only [hr,ht₁]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ((sine_sum hh).1.sum_le_tsum
      (F.filter fun x => x ∉ box r) (fun x _ => (sine_bounds hh x).1)) (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    have hr := lt_of_not_ge (mt radius_le.mp (Finset.mem_filter.mp hx).2)
    have hd : (s:ℝ) / t < radius x := (Nat.floor_lt (by positivity)).mp hr
    have h₁ : (s:ℝ) ≤ t * (1 + radius x : ℝ) := by
      linarith only [(div_lt_iff₀ ht).mp hd,ht]
    have hl := (sine_bounds hh x).1
    rw [exterior]
    split_ifs with hx'
    · exact mul_nonneg (by positivity) hl
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ((hp x hx').trans ?_) hl
    rw [div_le_iff₀ (by positivity),mul_assoc (C * harmonic h ^ 2) (Real.sqrt _) (1 + _)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)

theorem exterior_cost (hh : 0 < h) (hs : 1 ≤ s) (hw : work s h ≤ 1)
    (hC : 0 < C)
    (hp : ∀ x ∉ box s, profile h x ≤ C * harmonic h ^ 2 * s / (1 + radius x : ℝ))
    (hr : h * magnet h * ∑' x, sine h x ≤ C * harmonic h ^ 2) :
    Summable (exterior s h) ∧
    h * magnet h * ∑' x, exterior s h x ≤
      53 * C ^ 2 * Real.sqrt (work s h) * harmonic h ^ 4 := by
  have hm := magnet_pos hh
  have hw' := work_pos hs hh
  refine ⟨summable_of_sum_le (exterior_nonneg hh s) (cut_sum hh hs hw hC hp),
    (mul_le_mul_of_nonneg_left
      (Real.tsum_le_of_sum_le (exterior_nonneg hh s) (cut_sum hh hs hw hC hp))
      (mul_nonneg hh.le hm.le)).trans ?_⟩
  let t := Real.sqrt (work s h)
  have ht : 0 < t := Real.sqrt_pos.mpr hw'
  have h₁ : h * magnet h * (52 * (s / t) * (C * harmonic h ^ 2 * s) ^ 2) =
      52 * C ^ 2 * t * harmonic h ^ 4 := by
    have he : t^2 = h * magnet h * (s:ℝ)^3 := Real.sq_sqrt hw'.le
    field_simp
    rw [he]
  rw [mul_add,h₁]
  linarith only [mul_le_mul_of_nonneg_left hr
    (show 0 ≤ C * harmonic h ^ 2 * t by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
end
