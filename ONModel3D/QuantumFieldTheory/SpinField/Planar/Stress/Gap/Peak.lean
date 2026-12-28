module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Quiet

/-!
# A maximizing radius for a nearly cubic insertion

Select a maximum of the weighted free prediction on an integer interval.
The lower endpoint is fixed as a small fraction of the mesh before its
resolution tends to infinity. A higher weight exponent forces the selected
radius away from the lower endpoint, while the normalization stays bounded.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Construction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : Tests} {c : Part}
    {p q u C D d : ℝ}

/-- One normalized row for the diagonal sequence. Both its support and
its test range are measured relative to the selected radius. -/
structure Row (ν : ProbabilityMeasure (SpinConfiguration 2)) (Q : Tests)
    (c : Part) (i : ℕ) (q : ℝ) where
  X : Observable
  r : ℕ
  n : ℕ
  admissible : Admissible c X
  support : DependsOn X (box r : Set Site)
  pos : 0 < r
  large : (i + 1) * r ≤ n
  unit : prediction X n = 1
  bound : ∀ k, r ≤ k → k ≤ n → (k : ℝ) ^ q * prediction X k ≤ (n : ℝ) ^ q
  quiet : Quiet ν Q (i + 1) n X (1 / ((i : ℝ) + 1))

private theorem choose_fraction (hq : p < q) (C D : ℝ) (hd : 0 < d) (i : ℕ) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ D * (i : ℝ) ^ q * (u ^ q * (C * u ^ (-p))) < d := by
  have ht : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp := ht.rpow_const (Or.inr (sub_nonneg.mpr hq.le))
  rw [Real.zero_rpow (sub_pos.mpr hq).ne'] at hp
  have h := hp.const_mul (D * (i : ℝ) ^ q * C)
  rw [mul_zero] at h
  obtain ⟨u, hu, hu', he⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    ((ht.eventually_lt_const zero_lt_one).and (h.eventually_lt_const hd))).exists
  refine ⟨u, hu, hu', ?_⟩
  rw [mul_assoc D]
  rwa [sub_eq_add_neg, Real.rpow_add (show 0 < u from hu), mul_assoc, mul_assoc,
    mul_left_comm C] at he

/-- Reach every fixed positive physical radius with the original support. -/
theorem Local.support_fraction {n : ℕ → ℕ} (Z : Local c n) (hu : 0 < u) :
    ∀ᶠ j in atTop, Z.r j ≤ ⌊u * n j⌋₊ := by
  obtain ⟨K, hK⟩ := exists_nat_gt u⁻¹
  have hku : 1 ≤ u * K := by simpa only [mul_comm] using (inv_le_iff_one_le_mul₀ hu).mp hK.le
  filter_upwards [Z.shrinks K] with j hj
  apply Nat.le_floor
  calc
    _ ≤ u * K * (Z.r j : ℝ) := le_mul_of_one_le_left (by positivity) hku
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hu.le

theorem fraction_grows {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    Tendsto (fun j => ⌊u * n j⌋₊) atTop atTop :=
  tendsto_nat_floor_atTop.comp
    ((tendsto_natCast_atTop_atTop.comp hn).const_mul_atTop hu)

theorem fraction_covers {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (hu : 0 < u) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ j in atTop, n j ≤ K * ⌊u * n j⌋₊ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / u)
  have hK' : 0 < K := Nat.cast_pos.mp ((by positivity : 0 < 2 / u).trans hK)
  refine ⟨K, hK', ?_⟩
  filter_upwards [(fraction_grows hn hu).eventually (eventually_ge_atTop 1)] with j hj
  have hlo : (1 : ℝ) ≤ ⌊u * n j⌋₊ := by exact_mod_cast hj
  have hle : (n j : ℝ) ≤ (2 / u) * ⌊u * n j⌋₊ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu, mul_comm (n j : ℝ)]
    linarith only [Nat.lt_floor_add_one (u * n j), hlo]
  exact_mod_cast hle.trans (mul_le_mul_of_nonneg_right hK.le (Nat.cast_nonneg _))

private theorem select_peak {s n i : ℕ} {X : Observable}
    (hs : 0 < s) (hs' : s ≤ n) (hfrac : (s : ℝ) ≤ u * n)
    (hq : 0 ≤ q) (hu : 0 < u) (hD : 0 < D)
    (hlo : d ≤ prediction X n)
    (hhi : prediction X s ≤ C * u ^ (-p))
    (hsmall : D * (i : ℝ) ^ q * (u ^ q * (C * u ^ (-p))) < d)
    (hcomp : ∀ k, s ≤ k → prediction X k ≤ D * prediction X s) :
    ∃ L : ℕ, s ≤ L ∧ L ≤ n ∧ i * s ≤ L ∧ d ≤ prediction X L ∧
      ∀ k, s ≤ k → k ≤ L → (k : ℝ) ^ q * prediction X k ≤ (L : ℝ) ^ q * prediction X L := by
  obtain ⟨L, hL, hmax⟩ := Finset.exists_max_image (Finset.Icc s n)
    (fun k : ℕ => (k : ℝ) ^ q * prediction X k) ⟨n, Finset.mem_Icc.mpr ⟨hs', le_rfl⟩⟩
  obtain ⟨hsL, hLn⟩ := Finset.mem_Icc.mp hL
  have hn : 0 < (n : ℝ) := by exact_mod_cast hs.trans_le hs'
  have hnq := Real.rpow_pos_of_pos hn q
  have hle : (n : ℝ) ^ q * d ≤ (L : ℝ) ^ q * prediction X L :=
    (mul_le_mul_of_nonneg_left hlo hnq.le).trans
      (hmax n (Finset.mem_Icc.mpr ⟨hs', le_rfl⟩))
  refine ⟨L, hsL, hLn, ?_, ?_, fun k hsk hk =>
    hmax k (Finset.mem_Icc.mpr ⟨hsk, hk.trans hLn⟩)⟩
  · by_contra! hlt
    have he : (L : ℝ) ≤ (i : ℝ) * (u * n) :=
      (show (L : ℝ) ≤ i * (s : ℝ) by exact_mod_cast hlt.le).trans
        (mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _))
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) he hq
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hu.le hn.le] at hpow
    apply hle.not_gt
    calc
      _ ≤ (i : ℝ) ^ q * (u ^ q * (n : ℝ) ^ q) * (D * (C * u ^ (-p))) :=
        mul_le_mul hpow ((hcomp L hsL).trans (mul_le_mul_of_nonneg_left hhi hD.le))
          (prediction_nonneg X L) (by positivity)
      _ = (n : ℝ) ^ q * (D * (i : ℝ) ^ q * (u ^ q * (C * u ^ (-p)))) := by ring
      _ < _ := mul_lt_mul_of_pos_left hsmall hnq
  · apply le_of_mul_le_mul_left _ hnq
    exact hle.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hLn) hq) (prediction_nonneg X L))

private theorem frequent_lower {n : ℕ → ℕ} {Z : Local c n}
    (h : ¬ Tendsto (fun j => prediction (Z.X j) (n j)) atTop (𝓝 0)) :
    ∃ d : ℝ, 0 < d ∧ ∃ᶠ j in atTop, d ≤ prediction (Z.X j) (n j) := by
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨d, hd, h⟩ := h
  refine ⟨d, hd, ?_⟩
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (prediction_nonneg _ _)] using h

/-- Failure at a degree slightly smaller than the weight supplies a
normalized row. Its predictions and test range are controlled at the
same selected integer radius, with no regularity required of a mirror
profile between lattice points. -/
theorem row_of_failure (hc : PredictionComparison IsBoundedObservable)
    (hfail : ¬ ClosedAt ν Q c p) (hq : 0 ≤ q) (hpq : p < q) (i : ℕ) :
    Nonempty (Row ν Q c i q) := by
  unfold ClosedAt at hfail
  push Not at hfail
  obtain ⟨n, hn, Z, hZ, hi, hbad⟩ := hfail
  obtain ⟨d, hd, hd'⟩ := frequent_lower hbad
  obtain ⟨C, _, hC⟩ := hZ
  obtain ⟨D, hD, hcomp⟩ := hc
  obtain ⟨u, hu, hu', hsmall⟩ := choose_fraction hpq C D hd (i+1)
  obtain ⟨K, hK, hcover⟩ := fraction_covers hn hu
  have hg := fraction_grows hn hu
  let e : ℝ := 1 / ((i : ℝ) + 1)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨j, hj, hj', hjp, hjs, hjc, hjb, hjq⟩ :=
    (hd'.and_eventually (hcover.and ((hg.eventually (eventually_gt_atTop 0)).and
      ((Z.support_fraction hu).and ((hg.eventually hcomp).and ((hC u hu hu').and
        (hi (K * (i + 1)) (d * e) (mul_pos hd he)))))))).exists
  let s := ⌊u * n j⌋₊
  have hs : (s : ℝ) ≤ u * n j := Nat.floor_le (by positivity)
  have hsn : s ≤ n j := by
    exact_mod_cast hs.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu'.le)
  have hsup : DependsOn (Z.X j) (box s : Set Site) := dependsOn_box_mono hjs (Z.support j)
  obtain ⟨L, hsL, hLn, hl, hm, hm'⟩ := select_peak hjp hsn hs hq hu hD hj hjb hsmall
    (hjc _ (Z.bounded j) hsup)
  have ha := hd.trans_le hm
  let a := (prediction (Z.X j) L)⁻¹
  have hquiet := ((hjq.rescale hK hLn
    (hj'.trans (Nat.mul_le_mul_left K hsL))).smul a)
  refine ⟨⟨a • Z.X j, s, L, (Z.admissible j).smul _, support_smul hsup _, hjp, hl,
    ?_, ?_, hquiet.mono le_rfl ?_⟩⟩
  · rw [prediction_smul, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
  · intro k hsk hk
    rw [prediction_smul, abs_of_pos (inv_pos.mpr ha), ← div_eq_inv_mul,
      ← mul_div_assoc, div_le_iff₀ ha]
    exact hm' k hsk hk
  · rw [abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_right hm he.le

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
