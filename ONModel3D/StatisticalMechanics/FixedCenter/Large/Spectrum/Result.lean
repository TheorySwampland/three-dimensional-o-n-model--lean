module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Integration
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Recursion
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Fold.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Scale
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Table
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus

/-! The pressure increase of a rotation is bounded by the curvature at a
transverse frequency which is a small power of the rotation,
uniform-phase-diagram/center/frequency.md, lines 100–124. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Filter PhaseDiagram
open Angle (cubeForm prediction)
open Fold (alternating period)
open scoped Topology Matrix

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem nonnegative (hβ : 0 ≤ β) (h : i ≠ j) : Nonnegative β i j :=
  fun _ a => Plane.torusCurvature_nonneg hβ h _ a

theorem stiffness_nonneg (hβ : 0 ≤ β) (h : i ≠ j) (n M q : ℕ) [NeZero n] [NeZero M] :
    0 ≤ stiffness β i j n M q :=
  div_nonneg (Plane.torusCurvature_nonneg hβ h _ _) (by positivity)

/-- The comparison for one table, whose twisted partition functions are
controlled along every covering. -/
theorem prismGain_le_of_average (h : i ≠ j) (hβ : 0 ≤ β) {L L' K q : ℕ} (hL : 0 < L)
    (hL' : 0 < L') (hK : 0 < K) {t A B : ℝ} (ht : 0 < t)
    (hg : ∀ c : Covering, ∀ᶠ n in atTop,
      torusGain (N := N) β (c.map n) i j (fun e => t * descend (c.map n) (alternating L L' K) e) ≤
        t^2 / 2 * Fintype.card (c.Cell n) * A)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℕ × ℕ in atTop,
      A ≤ stiffness β i j (side z.1) (side z.2) q + B + ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ m in atTop,
      prismGain β i j (side m) (side k) t ≤ stiffness β i j (side m) (side k) q + B + ε := by
  refine Fold.eventually_of_covering fun m hm hkm => ?_
  have hz : Tendsto (fun k => (m k,k)) atTop (atTop : Filter (ℕ × ℕ)) := by
    rw [← prod_atTop_atTop_eq]
    exact hm.prodMk tendsto_id
  filter_upwards [Fold.covering_prismGain_le h hβ hK hL hL' m hm (Eventually.of_forall hkm) t,
    hg (Fold.skewCovering m hm),hz.eventually (ha (ε/2) (half_pos hε)),
    (Fold.tendsto_surface β t).eventually (gt_mem_nhds (half_pos hε))] with k h1 h2 h3 h4
  have hc : (0:ℝ) < Fintype.card ((Fold.skewCovering m hm).Cell k) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have h5 : 2 * torusGain (N := N) β ((Fold.skewCovering m hm).map k) i j
      (fun e => t * descend ((Fold.skewCovering m hm).map k) (alternating L L' K) e) /
        (t^2 * Fintype.card ((Fold.skewCovering m hm).Cell k)) ≤ A := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h2]
  linarith only [h1,h3,h4,h5]

/-- The bound for small rotations. -/
theorem frequency_small (hN : 12 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (h : i ≠ j) {a : ℝ} (ha : 0 < a) (ha1 : a < 4/1701) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C t₁ : ℝ, 0 ≤ C ∧ 0 < t₁ ∧ ∀ t : ℝ, 0 < t → t ≤ t₁ → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ᶠ m in atTop, prismGain β i j (side m) (side k) t ≤
        stiffness β i j (side m) (side k) ⌈t^(-a)⌉₊ + C * t^δ + ε := by
  obtain ⟨p,s,hs,hp0,hp1,hp,has⟩ := exists_exponent ha ha1
  obtain ⟨ε₀,hε₀,hA⟩ := Angle.exists_admissible hp0 hp1
  let ε := min ε₀ s
  have hε : 0 < ε := lt_min hε₀ hs
  have hεs : ε ≤ s := min_le_right _ _
  have A : Angle.Admissible p ε := hA ε hε (min_le_left _ _)
  obtain ⟨C,t₀,hC,ht₀,ht₀1,hI⟩ := exists_integration_bound hN hβ hz h A
  obtain ⟨r,hr,hr1,hs8⟩ := Angle.exists_small hε (by norm_num : (0:ℝ) < 8)
  let c : ℝ := 128 * (4 + (a + s) / s) * C
  have hc : 0 ≤ c := by positivity
  refine ⟨ε/2,half_pos hε,β * 91 + 7890075648 * c + 4 * β + C,min (min t₀ r) (1/2),by positivity,
    lt_min (lt_min ht₀ hr) (by norm_num),fun t h0 ht η hη => ?_⟩
  have h2 : t ≤ 1/2 := ht.trans (min_le_right _ _)
  have h1 : t ≤ 1 := by linarith
  have ht0 : t ≤ t₀ := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have h8 := hs8 t h0 (ht.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hd,_,hb,htr,hg⟩ := hI t h0 ht0
  let m := Angle.width p t
  let d := Angle.collar p ε t
  let q := Angle.width a t
  let l := half a s t
  let k₀ := thick a s t
  have hpos : 0 < t^ε := Real.rpow_pos_of_pos h0 _
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (width_pos h0)
  have hdm : 4 * d ≤ m := by
    have h3 := (A.collar_bounds h0 h1 (by linarith)).2.2.1
    rw [div_le_iff₀ hm] at h3
    have h4 := mul_le_mul_of_nonneg_right h8 hm.le
    have h5 : (4:ℝ) * d ≤ m := by linarith only [h3,h4]
    exact_mod_cast h5
  have hq : 2 ≤ q := by
    have h3 : (1:ℝ) < t^(-a) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg h0 (by linarith)
      (by linarith)
    exact Nat.lt_ceil.mpr (by exact_mod_cast h3)
  have hl : 0 < l := half_pos' h0
  have hw : m - 2 * d + 1 ≤ l^2 :=
    width_add_one_le h0 h1 (by linarith) hd (by omega)
  obtain ⟨L,L',K,hL,hL',hK,hT⟩ := exists_table (q := q) (nonnegative hβ.le h) hβ hz h hd hdm hq hl
    (half_le_thick h0) hw hb
  have i1 : NeZero (period L L' K) := ⟨(Fold.period_pos hL hL' hK).ne'⟩
  have hD : ∀ x : ℝ, ε/2 ≤ x → t^x ≤ t^(ε/2) := fun x hx =>
    Angle.rpow_le_rpow_of_le_one h0 h1 hx
  have e1 := mul_le_mul_of_nonneg_left ((main_error h0 h1 ha.le hs hp).trans
    (mul_le_mul_of_nonneg_left (hD (s/2) (by linarith)) (by norm_num))) hβ.le
  have hΛ : (0:ℝ) ≤ 1 + Real.log (2 * l) := by
    have h3 : (1:ℝ) ≤ l := by exact_mod_cast hl
    linarith [Real.log_nonneg (by linarith : (1:ℝ) ≤ 2 * l)]
  have e2 : ((m:ℝ)^3)⁻¹ * (k₀ * l^2 * (1 + Real.log (2 * l)) *
      (prediction N β h m d hd).trace) ≤ c * t^(ε/2) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr (by positivity))
      (by positivity)).trans ?_
    exact (trace_error h0 h1 ha.le hs hp hεs hC.le).trans
      (mul_le_mul_of_nonneg_left (hD s (by linarith)) hc)
  have e3 : 32 * β * ((l:ℝ) / k₀) ≤ 4 * β * t^(ε/2) := by
    have h3 := mul_le_mul_of_nonneg_left ((half_div_thick (a := a) h0 h1 hs.le).trans
      (div_le_div_of_nonneg_right (hD s (by linarith)) (by norm_num : (0:ℝ) ≤ 8)))
      (show 0 ≤ 32 * β by positivity)
    refine h3.trans_eq ?_
    ring
  refine prismGain_le_of_average (A := average (period L L' K)
    (cubeForm N β h m d hd (alternating L L' K)) + C * t^(ε/2)) h hβ.le hL hL' hK h0
    (fun c => ?_) (fun ε' hε' => ?_) hη
  · have h3 := hg c (period L L' K) (alternating L L' K) (Fold.abs_alternating_le L L' K)
      (fun x z k => Fold.alternating_period hK L L' x z k)
    rw [average_eq_sum] at h3
    exact h3
  · filter_upwards [hT ε' hε'] with z hz'
    refine (add_le_add_left hz' _).trans ?_
    change _ ≤ stiffness β i j (side z.1) (side z.2) q + _ + _
    linarith only [e1,e2,e3]

/-- The pressure increase is bounded by the curvature of a slow transverse
wave when the spontaneous magnetization vanishes. -/
theorem frequencyBound (hN : 12 ≤ N.val) (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (h : i ≠ j) : FrequencyBound β i j := by
  intro a ha ha1
  obtain ⟨δ,hδ,C,t₁,hC,ht₁,hsmall⟩ := frequency_small hN hβ hz h ha ha1
  have hx : 0 < t₁^δ := Real.rpow_pos_of_pos ht₁ _
  refine ⟨δ,hδ,C + 2 * β / t₁^δ,fun t h0 h1 ε hε => ?_⟩
  have hy : 0 < t^δ := Real.rpow_pos_of_pos h0 _
  rcases le_total t t₁ with ht | ht
  · filter_upwards [hsmall t h0 ht ε hε] with k hk
    filter_upwards [hk] with m hm
    have h2 : 0 ≤ 2 * β / t₁^δ * t^δ := by positivity
    linarith only [hm,h2]
  · refine Eventually.of_forall fun k => ?_
    have h2 := (Charge.rateBounded hβ.le h (side k) t h0 h1).2
    filter_upwards [((Charge.hasRate hβ.le h).side (side k) h0 h1).eventually
      (gt_mem_nhds (show rate β i j (side k) t < 2 * β + ε by linarith))] with m hm
    have h3 := stiffness_nonneg hβ.le h (side m) (side k) ⌈t^(-a)⌉₊
    have h4 : t₁^δ ≤ t^δ := Real.rpow_le_rpow ht₁.le ht hδ.le
    have h5 : 2 * β ≤ 2 * β / t₁^δ * t^δ := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hx]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 0 ≤ C * t^δ := by positivity
    linarith only [hm,h3,h5,h6]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
