module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Insert

/-! Keep the second endpoint fixed when choosing the annulus. Cancel
the visit weights in each column and restore its two-point factor
before summing over the first endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice

open History NonGaussian Threshold Qualification Bridge
open Long.Outward (multiple_lower inner_fraction ringSites background_pos_or_zero)
open Relative.Probe (multiplier price price_pos away column_bound Large)
open NearLeg (width width_pos)

variable {ν : State} {R L : ℕ} {d ρ C κ : ℝ} {E U : Finset Site} {y : Site}

private theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < R)
    (hd : 0 < d) (hg : d * boxDensity ν R ≤ axial ν (3 * multiplier L * R))
    (hy : y ∈ box (8*R)) (he : E ⊆ ringSites L R)
    {t : ℝ} (ht : 0 < t) (hsig : ∀ z ∈ E, t ≤ background ν y 0 z) (x : Site) :
    t * (∑ z ∈ E, fourPoint ν 0 z x y) ≤
      4 * (price L d * boxSum ν R) * fourPoint ν 0 0 x y := by
  have hp := price_pos L hd
  have hX := boxSum_pos hν R
  have h₀ : (0 : Site) ∈ box (L*R) := by rw [Critical.mem_box_norm, norm_zero]; positivity
  have hb := away hν hg hy h₀
  rw [sub_zero] at hb
  have hc := (directed_window hν y x).cancel (background_pos_or_zero hν y) E ht
    (mul_pos hp hX).le hsig (fun _ hw => column_bound hν hr he hw hy hd hb)
  have hY := twoPoint_pos hν y
  have hmul (z : Site) : background ν y z x * twoPoint ν y = fourPoint ν 0 z x y :=
    div_mul_cancel₀ _ hY.ne'
  have h := mul_le_mul_of_nonneg_right hc hY.le
  rw [mul_assoc t, Finset.sum_mul, mul_assoc (4 * _)] at h
  simpa only [hmul] using h

private theorem sum_transfer (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < R)
    (hd : 0 < d) (hg : d * boxDensity ν R ≤ axial ν (3 * multiplier L * R))
    (hy : y ∈ box (8*R)) (he : E ⊆ ringSites L R)
    {a b w : ℝ} (ht : 0 < b * w)
    (hsig : ∀ z ∈ E, b * w ≤ background ν y 0 z)
    (hi : a * boxSum ν R ^ 2 ≤ ∑ x ∈ U, ∑ z ∈ E, fourPoint ν 0 z x y) :
    a * b / (4 * price L d) * boxSum ν R * w ≤ ∑ x ∈ U, fourPoint ν 0 0 x y := by
  have hp := price_pos L hd
  have hX := boxSum_pos hν R
  have h := Finset.sum_le_sum (s := U) fun x _ => transfer hν hr hd hg hy he ht hsig x
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (price L d * boxSum ν R) by positivity)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hi ht.le).trans h)
  field_simp

theorem single (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr' : ρ < 3)
    (hC : 1 ≤ C) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ i : ℕ, 1 ≤ i →
      Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      κ * boxDensity ν (2^i) ≤ axial ν (2^i) →
      ∀ U : Finset Site, U ⊆ box (8*2^i) → Large (2^i) U → ∀ y ∈ box (8*2^i),
        c * boxSum ν (2^i) * width ν ρ i ≤ ∑ x ∈ U, fourPoint ν 0 0 x y := by
  obtain ⟨L,δ,_,hδ,hE⟩ := inner_fraction hν hρ hr' hC hκ
  obtain ⟨d,hd,hl⟩ := multiple_lower hν hκ (3 * multiplier L)
  obtain ⟨a,ha,hi⟩ := Slice.inserted hν L hd hδ
  have hp := price_pos L hd
  have hc := zero_lt_one.trans_le hC
  refine ⟨a * (δ/C) / (4 * price L d), by positivity, ?_⟩
  intro i hi' hreg hax U hu hh y hy
  have hr : 0 < (2 : ℕ)^i := by positivity
  have hg := hl _ hr (Even.pow_of_ne_zero (by decide : Even (2 : ℕ)) (by omega)) hax
  obtain ⟨E,he,hs,hz⟩ := hE i hi' hreg hax y
  have hw : width ν ρ i ≤ C * amplitude ν (2^i) :=
    (Long.Range.dyadicWeight_le_weight ..).trans ((Long.Range.regular_iff_weight hr).mp hreg)
  have hb : δ/C * width ν ρ i ≤ δ * amplitude ν (2^i) :=
    (mul_le_mul_of_nonneg_left hw (div_pos hδ hc).le).trans_eq (by field_simp)
  exact sum_transfer hν hr hd hg hy he (mul_pos (div_pos hδ hc) (width_pos hν ρ i))
    (fun z hz' => hb.trans (hz z hz')) (hi hr hg hu hy he hs hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice
