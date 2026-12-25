module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis.Plane

/-! Transfer of a square average between two scales, continuity/prediction.md (5).
The reflected pairing of a square is a convex function of the height, so its drop
beyond a large height is controlled by the drop near a small one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis

open MeasureTheory ProbabilityTheory Finset
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {φ : Spin N → ℝ} {T : Site → ℝ}

/-- The reflected pairing of a finite set at height `s`. -/
def slab (T : Site → ℝ) (A : Finset Site) (s : ℕ) : ℝ :=
  ∑ q ∈ A, ∑ q' ∈ A, T (q - q' + Pi.single 0 (s : ℤ))

theorem convex_drop {V : ℕ → ℝ} (hc : ∀ n, V (n + 1) - V (n + 2) ≤ V n - V (n + 1))
    {r R : ℕ} (hr : 2 * r ≤ R) :
    (r : ℝ) * (V R - V (4 * R)) ≤ 3 * R * (V r - V (2 * r)) := by
  let D (s : ℕ) := V s - V (s + 1)
  have hD : Antitone D := antitone_nat_of_succ_le hc
  have hs (a m : ℕ) : ∑ i ∈ range m, D (a + i) = V a - V (a + m) :=
    sum_range_sub' (fun i => V (a + i)) m
  have h1 := sum_le_card_nsmul (range (3 * R)) (fun i => D (R + i)) (D R)
    fun i _ => hD (Nat.le_add_right R i)
  have h2 := card_nsmul_le_sum (range r) (fun i => D (r + i)) (D R)
    fun i hi => hD (by have := mem_range.mp hi; omega)
  rw [hs,card_range,nsmul_eq_mul,show R + 3 * R = 4 * R by ring] at h1
  rw [hs,card_range,nsmul_eq_mul,← two_mul] at h2
  push_cast at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r)
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 3 * (R : ℝ))
  linarith only [h3,h4]

namespace IsReading

theorem slab_convex (h : IsReading ν φ T) {A : Finset Site} (hA : ∀ q ∈ A, q 0 = 0) (n : ℕ) :
    slab T A (n + 1) - slab T A (n + 2) ≤ slab T A n - slab T A (n + 1) := by
  let F (σ : SpinConfiguration N) := ∑ q ∈ A, φ (σ q)
  have hF : IsLocalL2 ν.toMeasure (A : Set Site) F := by
    have hc : Continuous F := continuous_finsetSum _ fun q _ => h.reading_continuous q
    exact ⟨hc.measurable,hc.memLp_of_hasCompactSupport (.of_compactSpace _),
      fun _ _ he => sum_congr rfl fun q hq => congrArg φ (he q hq)⟩
  have hp (s : ℕ) : (Normal.axis 0).pair ν.toMeasure 0 F F s = slab T A s := by
    have hc := covariance_fun_sum_fun_sum' (μ := ν.toMeasure) (s := A) (t := A)
      (X := fun q (σ : SpinConfiguration N) => φ (σ q))
      (Y := fun q (σ : SpinConfiguration N) => φ (σ ((Normal.axis 0).mirror (0 - s) q)))
      (fun q _ => (h.site q).memLp) (fun q _ => (h.site _).memLp)
    refine hc.trans (sum_congr rfl fun q _ => sum_congr rfl fun q' hq' => ?_)
    rw [h.pair]
    congr 1
    have hv : (-(s : ℤ)) • (Pi.single 0 1 : Site) = -Pi.single 0 (s : ℤ) := by
      rw [← Pi.single_smul,← Pi.single_neg]
      simp
    rw [Normal.mirror,Normal.axis_ht,hA q' hq',mul_zero,sub_zero,zero_sub,Normal.axis_v,hv]
    abel
  have hc := (Normal.axis 0).pair_convex h.positive (k := 0) A.finite_toSet
    (fun q hq => by
      change 0 ≤ (Normal.axis 0).ht q
      rw [Normal.axis_ht,hA q hq]
      simp) hF n
  simpa only [hp] using hc

theorem slab_drop (h : IsReading ν φ T) {r : ℕ} (hr : 1 ≤ r) (J : ℕ) {d : ℕ}
    (hd : 2 * d ≤ 16 * (2 ^ J * r)) :
    slab T (tile 0 d) r - slab T (tile 0 d) (2 * r) ≤ ((tile 0 d).card : ℝ) *
      (5400 * (r : ℝ) ^ 2 * ∑ k ∈ range (J + 1), T (axis (2 ^ k * r))) := by
  let g (z : Site) := |T (z + Pi.single 0 (r : ℤ)) - T (z + Pi.single 0 (2 * (r : ℤ)))|
  rw [slab,slab,← sum_sub_distrib,← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun q hq => ?_
  rw [← sum_sub_distrib]
  refine le_trans ?_ (h.tile_drop hr J)
  have hi : Set.InjOn (fun q' : Site => q - q') (tile 0 d) := fun a _ b _ he => sub_right_injective he
  calc
    _ ≤ ∑ q' ∈ tile 0 d, g (q - q') := sum_le_sum fun q' _ => by
      push_cast
      exact le_abs_self _
    _ = ∑ z ∈ (tile 0 d).image fun q' => q - q', g z := (sum_image hi).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => abs_nonneg _
      intro z hz
      obtain ⟨q',hq',rfl⟩ := mem_image.mp hz
      obtain ⟨h0,h1⟩ := mem_tile hq
      obtain ⟨h0',h1'⟩ := mem_tile hq'
      refine Fintype.mem_piFinset.mpr fun i => ?_
      by_cases hi0 : i = 0
      · subst i
        simp [h0,h0']
      · rw [ite_eq_right hi0,mem_Icc]
        have := h1 i hi0
        have := h1' i hi0
        dsimp only [Pi.sub_apply]
        omega

/-- At a doubling scale the axial value is controlled by its value four times
farther and by the transferred drop from a smaller scale. -/
theorem compare : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {φ : Spin N → ℝ} {T : Site → ℝ},
      IsReading ν φ T → ∀ r J : ℕ, 1 ≤ r → 1 ≤ J →
        T (axis (2 ^ J * r / 8)) ≤ 16 * T (axis (2 ^ J * r)) →
          T (axis (2 ^ J * r)) ≤ 2 * T (axis (4 * (2 ^ J * r))) +
            C / 2 ^ J * ∑ k ∈ range (J + 1), T (axis (2 ^ k * r)) := by
  obtain ⟨δ,hδ,hδ1,hn⟩ := near 16
  refine ⟨129600 / δ ^ 2,by positivity,?_⟩
  intro N ν φ T h r J hr hJ hg
  let R := 2 ^ J * r
  change T (axis R) ≤ 2 * T (axis (4 * R)) + _
  let S := ∑ k ∈ range (J + 1), T (axis (2 ^ k * r))
  have hS : 0 ≤ S := sum_nonneg fun k _ => h.nonneg _
  have hrR : 2 * r ≤ R := Nat.mul_le_mul_right r
    ((show 2 = 2 ^ 1 by rfl).trans_le (Nat.pow_le_pow_right (by decide) hJ))
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.mpr (by omega)
  let d := ⌊δ * R / 2⌋₊
  have hd : 2 * (d : ℝ) ≤ δ * R := by
    have := Nat.floor_le (by positivity : 0 ≤ δ * R / 2)
    linarith
  have hd' : δ * R < 2 * (2 * (d : ℝ) + 1) := by
    have := Nat.lt_floor_add_one (δ * R / 2)
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have hdR : 2 * d ≤ R := by
    exact_mod_cast hd.trans (mul_le_of_le_one_left hR0.le hδ1)
  let A := tile 0 d
  let c : ℝ := A.card
  have hc0 : 0 < c := by
    change (0 : ℝ) < ((tile 0 d).card : ℝ)
    rw [card_tile]
    positivity
  have hc : δ ^ 2 * (R : ℝ) ^ 2 ≤ 4 * c := by
    change _ ≤ 4 * ((tile 0 d).card : ℝ)
    rw [card_tile,← mul_pow]
    push_cast
    have := pow_le_pow_left₀ (by positivity : 0 ≤ δ * R) hd'.le 2
    linarith only [this]
  have hA (q : Site) (hq : q ∈ A) : q 0 = 0 := by simpa using (mem_tile hq).1
  have hlow : c * (c * (T (axis R) / 2)) ≤ slab T A R := by
    rw [slab,← nsmul_eq_mul (n := A.card)]
    refine card_nsmul_le_sum _ _ _ fun q hq => ?_
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun q' hq' => ?_
    have hw : ‖q - q' + Pi.single 0 (R : ℤ) - axis R‖ ≤ δ * R := by
      rw [axis,add_sub_cancel_right]
      refine le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_) hd
      rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
      have hi : ((q - q') i).natAbs ≤ 2 * d := by
        by_cases hi0 : i = 0
        · subst i
          simp [hA q hq,hA q' hq']
        · have := (mem_tile hq).2 i hi0
          have := (mem_tile hq').2 i hi0
          rw [Pi.sub_apply]
          omega
      exact_mod_cast hi
    linarith only [(abs_le.mp (hn h R _ hg hw)).1]
  have hup : slab T A (4 * R) ≤ c * (c * T (axis (4 * R))) := by
    rw [slab,← nsmul_eq_mul (n := A.card)]
    refine sum_le_card_nsmul _ _ _ fun q hq => ?_
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun q' hq' => ?_
    refine (h.le_coord _ 0).trans_eq ?_
    rw [Pi.add_apply,Pi.sub_apply,hA q hq,hA q' hq',Pi.single_eq_same,sub_zero,zero_add,
      Int.natAbs_natCast]
  have hdrop := h.slab_drop hr J (d := d) (by omega)
  have hcv := convex_drop (h.slab_convex hA) hrR
  have h3 := mul_le_mul_of_nonneg_left hdrop (by positivity : 0 ≤ 3 * (R : ℝ))
  have h4 : (r : ℝ) * c * (c * (T (axis R) / 2 - T (axis (4 * R)))) ≤
      r * c * (16200 * R * r * S) := by
    have h5 := mul_le_mul_of_nonneg_left (sub_le_sub hlow hup) hr0.le
    calc
      _ = (r : ℝ) * (c * (c * (T (axis R) / 2)) - c * (c * T (axis (4 * R)))) := by ring
      _ ≤ _ := h5.trans (hcv.trans h3)
      _ = _ := by ring
  have h5 := le_of_mul_le_mul_left h4 (by positivity)
  have hratio : (R : ℝ) = 2 ^ J * r := by unfold R; push_cast; rfl
  have hC : 129600 / δ ^ 2 / 2 ^ J * S = 129600 * r * S / (δ ^ 2 * R) := by
    rw [hratio]
    field_simp
  change _ ≤ _ + 129600 / δ ^ 2 / 2 ^ J * S
  rw [hC]
  by_cases hneg : T (axis R) / 2 - T (axis (4 * R)) ≤ 0
  · have : 0 ≤ 129600 * r * S / (δ ^ 2 * R) := by positivity
    linarith only [hneg,this]
  · have hpos := (not_le.mp hneg).le
    have h6 := (mul_le_mul_of_nonneg_right hc hpos).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℝ) ≤ 4)))
    have h7 : δ ^ 2 * R * (T (axis R) / 2 - T (axis (4 * R))) ≤ 64800 * r * S := by
      refine le_of_mul_le_mul_left ?_ hR0
      linarith only [h6]
    have h8 : T (axis R) / 2 - T (axis (4 * R)) ≤ 64800 * r * S / (δ ^ 2 * R) :=
      (le_div_iff₀' (by positivity)).mpr h7
    have h9 : 129600 * r * S / (δ ^ 2 * R) = 2 * (64800 * r * S / (δ ^ 2 * R)) := by ring
    rw [h9]
    linarith only [h8]

end IsReading
end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Axis
end
