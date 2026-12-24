module

public import ONModel3D.StatisticalMechanics.Stiffness.Merge.Result

/-! The stiffness at a transverse frequency in large volumes. The comparison
of two planes with one plane and an upper bound of the rate on prisms both
pass to the limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge

open FixedCenter.Large FixedCenter.Large.Charge Filter

variable {N : ℕ+}

/-- The stiffness of long prisms with the cross-section of side `M`. -/
def sectionStiffness (β : ℝ) (i j : Fin N) (M q : ℕ) [NeZero M] : ℝ :=
  limsup (fun m : ℕ => stiffness β i j (side m) M q) atTop

/-- The stiffness at the transverse frequency `π / q` in large sections. -/
def bulkStiffness (β : ℝ) (i j : Fin N) (q : ℕ) : ℝ :=
  limsup (fun k : ℕ => sectionStiffness β i j (side k) q) atTop

variable {β : ℝ} {i j : Fin N}

theorem isBounded_stiffness (hβ : 0 ≤ β) (hij : i ≠ j) (M q : ℕ) [NeZero M] :
    IsBoundedUnder (· ≤ ·) atTop fun m : ℕ => stiffness β i j (side m) M q :=
  isBoundedUnder_of ⟨4 * β, fun _ => stiffness_le hβ hij _ _ _⟩

theorem isCobounded_stiffness (hβ : 0 ≤ β) (hij : i ≠ j) (M q : ℕ) [NeZero M] :
    IsCoboundedUnder (· ≤ ·) atTop fun m : ℕ => stiffness β i j (side m) M q :=
  (isBoundedUnder_of ⟨0, fun _ => stiffness_nonneg hβ hij _ _ _⟩ :
    IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le

theorem sectionStiffness_nonneg (hβ : 0 ≤ β) (hij : i ≠ j) (M q : ℕ) [NeZero M] :
    0 ≤ sectionStiffness β i j M q :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ => stiffness_nonneg hβ hij _ _ _)
    (isBounded_stiffness hβ hij M q)

theorem sectionStiffness_le (hβ : 0 ≤ β) (hij : i ≠ j) (M q : ℕ) [NeZero M] :
    sectionStiffness β i j M q ≤ 4 * β :=
  limsup_le_of_le (isCobounded_stiffness hβ hij M q)
    (Eventually.of_forall fun _ => stiffness_le hβ hij _ _ _)

theorem isBounded_section (hβ : 0 ≤ β) (hij : i ≠ j) (q : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop fun k : ℕ => sectionStiffness β i j (side k) q :=
  isBoundedUnder_of ⟨4 * β, fun _ => sectionStiffness_le hβ hij _ _⟩

theorem isCobounded_section (hβ : 0 ≤ β) (hij : i ≠ j) (q : ℕ) :
    IsCoboundedUnder (· ≤ ·) atTop fun k : ℕ => sectionStiffness β i j (side k) q :=
  (isBoundedUnder_of ⟨0, fun _ => sectionStiffness_nonneg hβ hij _ _⟩ :
    IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le

theorem bulkStiffness_nonneg (hβ : 0 ≤ β) (hij : i ≠ j) (q : ℕ) : 0 ≤ bulkStiffness β i j q :=
  le_limsup_of_frequently_le (Frequently.of_forall fun _ => sectionStiffness_nonneg hβ hij _ _)
    (isBounded_section hβ hij q)

/-- A bound of the bulk stiffness holds on all long prisms over all large
sections. -/
theorem eventually_stiffness_lt (hβ : 0 ≤ β) (hij : i ≠ j) {q : ℕ} {c : ℝ}
    (h : bulkStiffness β i j q < c) :
    ∀ᶠ k in atTop, ∀ᶠ m in atTop, stiffness β i j (side m) (side k) q < c :=
  (eventually_lt_of_limsup_lt h (isBounded_section hβ hij q)).mono fun _ hk =>
    eventually_lt_of_limsup_lt hk (isBounded_stiffness hβ hij _ q)

/-- Two planes merge in large volumes. -/
theorem two_bulkStiffness_le (hN : 4 ≤ N.val) (hβ : 0 ≤ β) (hij : i ≠ j) {q : ℕ} {η ε : ℝ}
    (hq : 1 ≤ q) (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1/4) :
    2 * bulkStiffness β i j q ≤
      (1 + ε) * bulkRate β i j η + mergeConstant 2 β / (ε^2 * (q * η)^2) := by
  let E := mergeConstant 2 β / (ε^2 * (q * η)^2)
  refine le_of_forall_pos_le_add fun e he => ?_
  have hb := rateBounded hβ hij
  have h1 : 0 < 1 + ε := by positivity
  let ε' := e / (2 + ε)
  have h2 : 0 < 2 + ε := by positivity
  have hε' : 0 < ε' := div_pos he h2
  have hee : (2 + ε) * ε' = e := mul_div_cancel₀ _ h2.ne'
  have hR : ∀ᶠ k in atTop, rate β i j (side k) η < bulkRate β i j η + ε' :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ hε') (hb.isBounded hη hη1)
  have h3 : bulkStiffness β i j q ≤ ((1 + ε) * bulkRate β i j η + E + e) / 2 := by
    refine limsup_le_of_le (isCobounded_section hβ hij q) ?_
    filter_upwards [hR, dvd_side hq] with k hk hd
    refine limsup_le_of_le (isCobounded_stiffness hβ hij _ q) ?_
    filter_upwards [two_stiffness_le hN hβ hij hq hd hη hη1 hε hε1 hε'] with m hm
    have h4 := mul_le_mul_of_nonneg_left hk.le h1.le
    change _ ≤ _ + E + ε' at hm
    rw [← hee]
    linarith only [hm, h4]
  linarith only [h3]

/-- A bound on all long prisms over all large sections holds for the bulk
quantities. -/
theorem bulkRate_le_of_prism (hβ : 0 ≤ β) (hij : i ≠ j) {q : ℕ} {t δ : ℝ} (ht : 0 < t)
    (ht1 : t ≤ 1) (h : ∀ᶠ k in atTop, ∀ᶠ m in atTop,
      prismGain β i j (side m) (side k) t ≤ stiffness β i j (side m) (side k) q + δ) :
    bulkRate β i j t ≤ bulkStiffness β i j q + δ := by
  refine le_of_forall_pos_le_add fun e he => ?_
  have hS : ∀ᶠ k in atTop, sectionStiffness β i j (side k) q < bulkStiffness β i j q + e / 2 :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (half_pos he)) (isBounded_section hβ hij q)
  refine limsup_le_of_le ((rateBounded hβ hij).isCobounded ht ht1) ?_
  filter_upwards [h, hS] with k hk hk'
  refine le_of_tendsto ((hasRate hβ hij).side (side k) ht ht1) ?_
  have h1 := eventually_lt_of_limsup_lt (lt_add_of_pos_right (sectionStiffness β i j (side k) q)
    (half_pos he)) (isBounded_stiffness hβ hij (side k) q)
  filter_upwards [hk, h1] with m hm hm'
  linarith only [hk', hm, hm']

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Merge
end
