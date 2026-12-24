module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Mean
public import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Ratio

/-! The kernel of a finite region, averaged over the signs outside it, counts the
marked paths which stay in the region. It is at most the kernel of the infinite
volume, and it decreases in every amplitude outside the region. Raising one
amplitude can therefore increase the kernel by at most the weight of the paths
which leave the region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple

open Filter Function MeasureTheory
open Color
open FixedCenter.Large.Wick (path)
open Mark (mass mass_pos pin pin_nonneg continuous_pin continuous_mass)

variable {β s r : ℝ} {S Ω : Finset Site} {a : Site → ℝ} {k x y : Site}

/-- The kernel of the marked paths which stay in S. -/
def inside (β s : ℝ) (S : Finset Site) (a : Site → ℝ) (x y : Site) : ℝ :=
  ∫ ω, boxKernel β s S (tinted ω a) x y ∂(Frozen.law β s a).toMeasure

theorem within_update (hk : k ∈ Ω) (a : Site → ℝ) (r : ℝ) :
    within Ω (update a k r) = update (within Ω a) ⟨k, hk⟩ r := by
  funext i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi
    simp [within]
  · have : i.val ≠ k := fun h => hi (Subtype.ext h)
    rw [update_of_ne hi, within, update_of_ne this, within]

theorem outer_update (hk : k ∈ Ω) (β s : ℝ) (a : Site → ℝ) (r : ℝ) :
    outer β s Ω (update a k r) = outer β s Ω a := by
  funext i
  refine congrArg (s + ·) (Finset.sum_congr rfl fun z hz => ?_)
  rw [update_of_ne]
  rintro rfl
  exact (Finset.mem_sdiff.mp hz).2 hk

theorem splice_update (hk : k ∉ S) (a : Site → ℝ) (q : ↥S → ℝ) (r : ℝ) :
    splice (update a k r) q = update (splice a q) k r := by
  funext z
  by_cases hz : z ∈ S
  · have : z ≠ k := fun h => hk (h ▸ hz)
    rw [update_of_ne this, splice, splice, dite_eq_left hz, dite_eq_left hz]
  · rw [splice_out _ _ hz]
    by_cases h : z = k
    · subst h
      simp
    · rw [update_of_ne h, update_of_ne h, splice_out _ _ hz]

theorem splice_nonneg (ha : ∀ x, 0 ≤ a x) {q : ↥S → ℝ} (hq : ∀ i, 0 ≤ q i) (z : Site) :
    0 ≤ splice a q z := by
  unfold splice
  split_ifs
  exacts [hq _, ha z]

/-- In a finite box the averaged kernel of a region decreases in the outer amplitudes. -/
theorem plusBox_boxKernel_anti (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (h : S ⊆ Ω)
    (hx : x ∈ S) (hy : y ∈ S) (hk : k ∈ Ω) (hkS : k ∉ S) (hr : r ∈ Set.Icc 0 (a k)) :
    plusBox β s a Ω (fun ω => boxKernel β s S (tinted ω a) x y) ≤
      plusBox β s (update a k r) Ω (fun ω => boxKernel β s S (tinted ω (update a k r)) x y) := by
  let D := mass (inner β Ω) (outer β s Ω a)
  let ι (i : ↥S) : ↥Ω := ⟨i.val, h i.property⟩
  let κ : ↥Ω := ⟨k, hk⟩
  let e (q : ↥S → ℝ) : ↥Ω → ℝ := within Ω (splice a q)
  have hD (R : ↥Ω → ℝ) : 0 < D R := mass_pos R
  have hw : within S (update a k r) = within S a := by
    funext i
    have hi : i.val ≠ k := fun hi => hkS (hi ▸ i.property)
    exact update_of_ne hi _ _
  have he (q : ↥S → ℝ) : within Ω (splice (update a k r) q) = update (e q) κ r := by
    rw [splice_update hkS, within_update hk]
  have h1 := mass_mul_plusBox β s a h hx hy
  have h2 := mass_mul_plusBox β s (update a k r) h hx hy
  rw [outer_update hk, hw, within_update hk] at h2
  simp only [he] at h2
  have cu : Continuous fun R : ↥Ω → ℝ => update R κ r := continuous_id.update κ continuous_const
  have ce : Continuous e := continuous_splice a
  have hsa : e (within S a) = within Ω a := congrArg (within Ω) (splice_within a)
  have h3 := path_le_mul (J := inner β S) (J' := inner β S)
    (g := fun i q => pin D (ι ⟨y, hy⟩) (ι i) (update (e q) κ r))
    (g' := fun i q => pin D (ι ⟨y, hy⟩) (ι i) (e q))
    (ρ := fun q => D (e q) / D (update (e q) κ r)) (inner_nonneg hβ) (fun _ _ => le_rfl)
    (fun i => (continuous_pin continuous_mass _ _).comp (cu.comp ce))
    (fun i => (continuous_pin continuous_mass _ _).comp ce) (fun i q => pin_nonneg _ _ _)
    (fun q _ => div_nonneg (hD _).le (hD _).le) (fun q hq i t ht => ?_) (fun i q hq => ?_)
    ⟨x, hx⟩ (r := within S a) fun i => ha i
  · change path _ _ _ _ ≤ D (e (within S a)) / D (update (e (within S a)) κ r) * _ at h3
    rw [hsa] at h3
    refine le_of_mul_le_mul_left ((h1.trans_le h3).trans_eq ?_) (hD (within Ω a))
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine congrArg _ ((div_eq_iff (hD _).ne').mpr ?_)
    rw [mul_comm]
    exact h2.symm
  · have hu : e (update q i t) = update (e q) (ι i) t := within_splice_update h a q i t
    simp only [hu]
    refine ratio_mono (inner_symm β Ω) (inner_nonneg hβ) (outer_nonneg hβ hs ha)
      (fun j => splice_nonneg ha hq _) (fun hik => hkS ?_) ?_ ?_
    · have : i.val = k := congrArg Subtype.val hik
      exact this ▸ i.property
    · exact (splice_out a q hkS).symm ▸ hr
    · exact (splice_in a q i).symm ▸ ht
  · unfold pin
    split_ifs
    · exact (div_mul_cancel₀ _ (hD _).ne').symm.le
    · rw [mul_zero]

theorem inside_nonneg (hβ : 0 ≤ β) (s : ℝ) (S : Finset Site) (a : Site → ℝ) (x y : Site) :
    0 ≤ inside β s S a x y := integral_nonneg fun _ => boxKernel_nonneg hβ s S _ x y

theorem inside_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (S : Finset Site) (x y : Site) :
    inside β s S a x y ≤ kernel β s a x y := integral_boxKernel_le hβ hs ha S x y

/-- The kernel of the inner paths decreases in the outer amplitudes. -/
theorem inside_anti (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hkS : k ∉ S)
    (hr : r ∈ Set.Icc 0 (a k)) (x y : Site) :
    inside β s S a x y ≤ inside β s S (update a k r) x y := by
  by_cases hm : x ∈ S ∧ y ∈ S
  · refine le_of_tendsto_of_tendsto
      (tendsto_plusBox hβ ha s (continuous_boxKernel_tinted β s S a x y))
      (tendsto_plusBox hβ (update_nonneg ha hr.1) s
        (continuous_boxKernel_tinted β s S (update a k r) x y)) ?_
    filter_upwards [eventually_ge_atTop (insert k S)] with Ω h
    exact plusBox_boxKernel_anti hβ hs ha ((Finset.subset_insert k S).trans h) hm.1 hm.2
      (h (Finset.mem_insert_self k S)) hkS hr
  · simp only [inside, boxKernel_out β s _ hm, integral_zero, le_refl]

/-- Raising the amplitude at one site increases the kernel by at most the weight
of the paths which leave a region without this site. -/
theorem kernel_sub_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (hkS : k ∉ S)
    (hr : r ∈ Set.Icc 0 (a k)) (x y : Site) :
    kernel β s a x y - kernel β s (update a k r) x y ≤
      kernel β s a x y - inside β s S a x y :=
  sub_le_sub_left ((inside_anti hβ hs ha hkS hr x y).trans
    (inside_le hβ hs (update_nonneg ha hr.1) S x y)) _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Decouple
end
