module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Near
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Axis sums against box sums, large-charge/tensorhardy.md (6). At a doubling
radius a square of the slice at the same height carries the axial value. The
other radii are absorbed because the threshold exceeds twice the ratio of volumes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory Finset
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {φ : Spin N → ℝ} {T : Site → ℝ}

/-- The axis sum with the weight of a shell. -/
def axisSum (T : Site → ℝ) (R : ℕ) : ℝ := ∑ u ∈ range (R + 1), (1 + (u : ℝ)) ^ 2 * T (axis u)

/-- The square of half-width `d` in the slice at height `u`. -/
def tile (u d : ℕ) : Finset Site :=
  Fintype.piFinset fun i => if i = 0 then {(u : ℤ)} else Icc (-(d : ℤ)) d

theorem card_tile (u d : ℕ) : (tile u d).card = (2 * d + 1) ^ 2 := by
  have h : ((d : ℤ) + 1 + d).toNat = 2 * d + 1 := by omega
  simp [tile,Fintype.card_piFinset,Fin.prod_univ_three,h,sq]

theorem mem_tile {u d : ℕ} {x : Site} (hx : x ∈ tile u d) :
    x 0 = u ∧ ∀ i, i ≠ 0 → (x i).natAbs ≤ d := by
  have h := Fintype.mem_piFinset.mp hx
  refine ⟨by simpa using h 0,fun i hi => ?_⟩
  have hs := h i
  rw [ite_eq_right hi,mem_Icc] at hs
  omega

namespace IsReading

theorem box_sum_le (h : IsReading ν φ T) (R : ℕ) :
    ∑ x ∈ box R, T x ≤ 26 * axisSum T R := by
  induction R with
  | zero =>
    have hb : box 0 = {(0 : Site)} := by
      ext x
      simp [box,funext_iff]
    have h0 : axis 0 = 0 := by simp [axis]
    have := h.nonneg 0
    rw [hb,sum_singleton,axisSum]
    simp only [zero_add,sum_range_one,h0,Nat.cast_zero,add_zero,one_pow,one_mul]
    linarith
  | succ R ih =>
    have hs := sum_sdiff (f := T) (QuantumFieldTheory.SpinField.Critical.Cut.box_subset R.le_succ)
    have ht : ∑ x ∈ box (R + 1) \ box R, T x ≤
        ((box (R + 1) \ box R).card : ℝ) * T (axis (R + 1)) := by
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      have hn := (mem_sdiff.mp hx).2
      have : ∃ i, R + 1 ≤ (x i).natAbs := by
        by_contra! hc
        exact hn (Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (by have := hc i; omega))
      obtain ⟨i,hi⟩ := this
      exact (h.le_coord x i).trans (h.antitone hi)
    have hc : ((box (R + 1) \ box R).card : ℝ) ≤ 26 * (1 + ((R + 1 : ℕ) : ℝ)) ^ 2 := by
      rw [card_sdiff_of_subset (QuantumFieldTheory.SpinField.Critical.Cut.box_subset R.le_succ),
        Pressure.box_card,Pressure.box_card]
      have hn : (2 * (R + 1) + 1) ^ 3 ≤ 26 * (1 + (R + 1)) ^ 2 + (2 * R + 1) ^ 3 := by
        exact Nat.le.intro (k := 2 * R ^ 2 + 56 * R + 78) (by ring)
      exact_mod_cast Nat.sub_le_iff_le_add.mpr hn
    have hm := ht.trans (mul_le_mul_of_nonneg_right hc (h.nonneg _))
    rw [axisSum,sum_range_succ,mul_add]
    unfold axisSum at ih
    linarith only [hs,ih,hm]

/-- Radii divided by eight, counted with multiplicity. -/
theorem axisSum_div (h : IsReading ν φ T) (R : ℕ) :
    ∑ u ∈ range (R + 1), (1 + (u : ℝ)) ^ 2 * T (axis (u / 8)) ≤ 512 * axisSum T R := by
  have key (n : ℕ) : ∑ u ∈ range (8 * n), (1 + (u : ℝ)) ^ 2 * T (axis (u / 8)) ≤
      512 * ∑ v ∈ range n, (1 + (v : ℝ)) ^ 2 * T (axis v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hq (q : ℕ) (hq : q ∈ range 8) :
          (1 + ((8 * n + q : ℕ) : ℝ)) ^ 2 * T (axis ((8 * n + q) / 8)) ≤
            64 * ((1 + (n : ℝ)) ^ 2 * T (axis n)) := by
        have hq' := mem_range.mp hq
        rw [show (8 * n + q) / 8 = n by omega,← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (h.nonneg _)
        exact_mod_cast (show (1 + (8 * n + q)) ^ 2 ≤ 64 * (1 + n) ^ 2 by
          rw [show 64 * (1 + n) ^ 2 = (8 + 8 * n) ^ 2 by ring]
          exact Nat.pow_le_pow_left (by omega) 2)
      have hs := sum_le_card_nsmul _ _ _ hq
      rw [card_range,nsmul_eq_mul] at hs
      rw [show 8 * (n + 1) = 8 * n + 8 by ring,sum_range_add,
        sum_range_succ (fun v : ℕ => (1 + (v : ℝ)) ^ 2 * T (axis v)),mul_add]
      push_cast at hs ⊢
      linarith only [hs,ih]
  exact (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega))
    fun u _ _ => mul_nonneg (by positivity) (h.nonneg _)).trans (key (R + 1))

theorem axisSum_le : ∃ C : ℝ, 0 < C ∧
    ∀ {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {φ : Spin N → ℝ} {T : Site → ℝ},
      IsReading ν φ T → ∀ R, axisSum T R ≤ C * ∑ x ∈ box R, T x := by
  obtain ⟨δ,hδ,hδ1,hn⟩ := near 1024
  refine ⟨16 / δ ^ 2,by positivity,?_⟩
  intro N ν φ T h R
  have hslice (u : ℕ) (hu : u ∈ range (R + 1)) : (1 + (u : ℝ)) ^ 2 * T (axis u) ≤
      8 / δ ^ 2 * (∑ x ∈ box R, if x 0 = (u : ℤ) then T x else 0) +
        1 / 1024 * ((1 + (u : ℝ)) ^ 2 * T (axis (u / 8))) := by
    have hsum : 0 ≤ ∑ x ∈ box R, if x 0 = (u : ℤ) then T x else 0 :=
      sum_nonneg fun x _ => by split_ifs <;> [exact h.nonneg x; exact le_rfl]
    have hw : 0 ≤ (1 + (u : ℝ)) ^ 2 := by positivity
    by_cases hg : T (axis (u / 8)) ≤ 1024 * T (axis u)
    · let d := ⌊δ * u⌋₊
      have hd : (d : ℝ) ≤ δ * u := Nat.floor_le (by positivity)
      have hd' : δ * u < d + 1 := Nat.lt_floor_add_one _
      have hdu : (d : ℝ) ≤ u := hd.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hδ1)
      have hdu' : d ≤ u := by exact_mod_cast hdu
      have huR := Nat.lt_succ_iff.mp (mem_range.mp hu)
      have hlow (x : Site) (hx : x ∈ tile u d) : T (axis u) / 2 ≤ T x := by
        obtain ⟨h0,hi⟩ := mem_tile hx
        have hnorm : ‖x - axis u‖ ≤ δ * u := by
          refine le_trans ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg d)).mpr fun i => ?_) hd
          rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast,Nat.cast_le]
          by_cases hz : i = 0
          · subst i
            simp [axis,h0]
          · simpa [axis,hz] using hi i hz
        linarith only [(abs_le.mp (hn h u x hg hnorm)).1]
      have hcard := card_nsmul_le_sum (tile u d) T _ hlow
      rw [card_tile,nsmul_eq_mul] at hcard
      have hle : ∑ x ∈ tile u d, T x ≤ ∑ x ∈ box R, if x 0 = (u : ℤ) then T x else 0 := by
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => h.nonneg x
        intro x hx
        obtain ⟨h0,hi⟩ := mem_tile hx
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr ?_,h0⟩
        by_cases hz : i = 0
        · subst i
          omega
        · have := hi i hz
          omega
      have hsq : δ ^ 2 * (1 + (u : ℝ)) ^ 2 ≤ 4 * (2 * (d : ℝ) + 1) ^ 2 := by
        rw [← mul_pow,show 4 * (2 * (d : ℝ) + 1) ^ 2 = (2 * (2 * (d : ℝ) + 1)) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity)
          (by linarith only [hd',hδ1,Nat.cast_nonneg (α := ℝ) d]) 2
      have ht := h.nonneg (axis u)
      have hb : 0 ≤ 1 / 1024 * ((1 + (u : ℝ)) ^ 2 * T (axis (u / 8))) :=
        mul_nonneg (by norm_num) (mul_nonneg hw (h.nonneg _))
      have hm := mul_le_mul_of_nonneg_right hsq ht
      push_cast at hcard
      refine le_trans ?_ (le_add_of_nonneg_right hb)
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      linarith only [hm,hcard,hle]
    · have hm := mul_le_mul_of_nonneg_left (not_le.mp hg).le hw
      have hp : 0 ≤ 8 / δ ^ 2 * (∑ x ∈ box R, if x 0 = (u : ℤ) then T x else 0) := by positivity
      linarith only [hm,hp]
  have hs := sum_le_sum hslice
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_comm] at hs
  have hone : ∑ x ∈ box R, ∑ u ∈ range (R + 1), (if x 0 = (u : ℤ) then T x else 0) ≤
      ∑ x ∈ box R, T x := by
    refine sum_le_sum fun x _ => ?_
    by_cases hx : ∃ u ∈ range (R + 1), x 0 = (u : ℤ)
    · obtain ⟨u,hu,he⟩ := hx
      rw [sum_eq_single_of_mem u hu fun v _ hv => ite_eq_right fun hc => hv (by omega)]
      split_ifs
      exact le_rfl
    · rw [sum_eq_zero fun u hu => ite_eq_right fun hc => hx ⟨u,hu,hc⟩]
      exact h.nonneg x
  have ha := h.axisSum_div R
  change axisSum T R ≤ _ at hs
  have hm := mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ 8 / δ ^ 2)
  rw [show 16 / δ ^ 2 = 2 * (8 / δ ^ 2) by ring]
  linarith only [hs,ha,hm]

end IsReading
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
end
