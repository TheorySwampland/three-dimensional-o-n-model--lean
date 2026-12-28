module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Sine.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Row

/-! The near transverse row, including its diagonal, has the scale of
the actual charge-two susceptibility in the original box. Relative
growth is used to sum all smaller shells in that same box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field

open NonGaussian Threshold Qualification StatisticalMechanics
open IntegerCharge.Growth.History (State)
open PhaseDiagram.Decay (axis)
open PhaseDiagram.Decay.Radial (rad_axis)
open Charge.Tail (radius radius_le envelope rowConstant rowConstant_pos sum_box_le)
open PhaseDiagram.Pressure (box_card)

variable {ν : State} {δ A b D h : ℝ} {s : ℕ}

/-- The positive-field axis is tested only at powers of two. -/
theorem sine_envelope (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (hD : 1 ≤ D)
    (hk : ∀ i : ℕ, 2^i ≤ s → Charge.axial (state h) (2^i) ≤ D * Charge.axial ν (2^i))
    (x : Site) (hx : x ∈ box s) : sine h x ≤ 1000 * D * envelope ν x := by
  have hd := zero_lt_one.trans_le hD
  obtain ⟨k,hk'⟩ := radius_coord x
  have h₁ : sine h x ≤ sine h (axis (radius x)) :=
    ((sine_reading hh).le_coord x k).trans_eq (by rw [hk'])
  by_cases h₀ : radius x = 0
  · have he : Charge.mass ν 0 / (box 0).card ≥ 1 := by
      simpa [box_card] using Charge.one_le_mass hν 0
    have ht := h₁
    rw [h₀,axis] at ht
    simp only [Nat.cast_zero,Pi.single_zero] at ht
    have hz := sine_neutral hh 0
    rw [Charge.kernel_zero] at hz
    rw [envelope,h₀]
    linarith only [ht,hz,hD,mul_le_mul_of_nonneg_left he hd.le]
  let i := Nat.log 2 (radius x)
  have hl : 2^i ≤ radius x := Nat.pow_log_le_self 2 h₀
  have hu : radius x ≤ 2 * 2^i := by
    rw [← pow_succ']
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have ht := h₁.trans ((sine_reading hh).antitone hl)
  have hz : 2 * sine h (axis (2^i)) ≤ D * Charge.axial ν (2^i) :=
    (sine_neutral hh _).trans (hk i (hl.trans (radius_le.mpr hx)))
  have hb : Charge.axial ν (2^i) ≤ 1000 * envelope ν x := by
    simpa only [envelope,Nat.cast_ofNat,show (125 : ℝ) * 2^3 = 1000 by norm_num] using
      Charge.axial_upper_of_le_mul hν (by decide : 0 < 2) hl hu
  linarith only [ht,hz,mul_le_mul_of_nonneg_left hb hd.le,(sine_bounds hh x).1]

theorem sine_box (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A) (hy : Charge.Regular (Charge.mass ν) δ A s)
    (hh : 0 < h) (hD : 1 ≤ D)
    (hk : ∀ i : ℕ, 2^i ≤ s → Charge.axial (state h) (2^i) ≤ D * Charge.axial ν (2^i)) :
    1 + ∑ x ∈ box s, sine h x ≤ (1 + 1000 * D * rowConstant δ A) * Charge.mass ν s := by
  have hp := zero_lt_one.trans_le hD
  rw [add_mul,one_mul,mul_assoc (1000 * D)]
  refine add_le_add (Charge.one_le_mass hν s) ?_
  refine (Finset.sum_le_sum (sine_envelope hν hh hD hk)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_box_le hν hδ hA hy) (by positivity)

/-- The volume factor uses the radius cubed and is uniform down to radius one. -/
theorem charge_volume (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 1 ≤ s → Charge.Regular (Charge.mass ν) δ A s →
      Charge.mass ν s ≤ C * (s:ℝ)^3 * amplitude ν s ^ 2 := by
  obtain ⟨L,c,_,hc,hl⟩ := Charge.kernel_lower_regular hν hδ hA 1
  have hp : 0 < Charge.axial ν L := kernel_pos hν _
  let a := min c (Charge.axial ν L)
  have ha : 0 < a := lt_min hc hp
  refine ⟨27 / a,by positivity,fun s hs hy => ?_⟩
  have hv : 0 < ((box s).card:ℝ) := Nat.cast_pos.mpr (Charge.Cube.card_pos _)
  have hm := Charge.mass_pos hν s
  have ht : a * (Charge.mass ν s / (box s).card) ≤ Charge.axial ν s := by
    rcases le_total L s with h|h
    · refine (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans
        (hl s h hy (axis s) ?_)
      rw [one_mul,PhaseDiagram.Decay.Radial.mem_box_iff,rad_axis]
    · exact (mul_le_of_le_one_right ha.le ((div_le_one hv).mpr (Charge.mass_le_card hν s))).trans
        ((min_le_right ..).trans (Charge.axial_antitone hν h))
  have hu : ((box s).card:ℝ) ≤ 27 * (s:ℝ)^3 := by
    rw [box_card]
    push_cast
    rw [show (27:ℝ) = 3^3 by norm_num,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [(Nat.one_le_cast.mpr hs : (1:ℝ) ≤ s)]) 3
  rw [← mul_div_assoc,div_le_iff₀ hv] at ht
  rw [amplitude,Real.sq_sqrt (Charge.axial_nonneg hν _),
    div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ ha]
  exact le_trans (mul_comm ..).le ((ht.trans (mul_le_mul_of_nonneg_left hu
    (Charge.axial_nonneg hν _))).trans_eq (by ring))

/-- No positive-field upper estimate is needed to control the diagonal. -/
theorem harmonic_volume (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ h : ℝ, 0 < h →
      b * Real.sqrt (boxDensity ν (2^j)) ≤ magnet h →
      Charge.mass ν (2^j) ≤ C * (↑((2:ℕ)^j):ℝ)^3 * harmonic h ^ 2 := by
  obtain ⟨D,hD,hd⟩ := charge_volume hν hδ hA
  obtain ⟨c,hc,hl⟩ := harmonic_lower hν hδ hA hy hb
  refine ⟨D/c^2,by positivity,fun j h hh hm => ?_⟩
  have ht := pow_le_pow_left₀ (mul_pos hc (amplitude_pos hν _)).le (hl j h hh hm) 2
  refine (hd _ (one_le_pow₀ one_le_two) (hy j)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_pow]
  exact le_of_eq (by field_simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field
