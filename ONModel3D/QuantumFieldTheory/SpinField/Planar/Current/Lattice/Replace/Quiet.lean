module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Defect

/-!
# Bond minus pair is invisible to magnetic words

Fix a large ratio between the scale of the test word and the half-width
of the pair, and refine the lattice. The reading converges to the error
of the continuum splitting, uniformly on each band of tests. That error
is small once the ratio is large.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open PointSplitting (displacement reach)
open scoped Topology
open Stress.Fixed.Gap (Quiet magneticTests pairing pairing_smul band band_distinct band_compact
  withCenter)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Lattice.Bound (IsLimit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}
    {m n J : ℕ} {a : ℕ → Spacing} {p : ℕ → ℕ} {h₀ δ : ℝ} {l : Fin n → Fin 2}

theorem insertion_pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (b : Spacing) (X : Observable) (l : Fin n → Fin 2) (x : Fin n → Site) :
    insertion ν z b X (spin ∘ l) 0 x = b.val⁻¹ ^ 2 * pairing ν X (spinWord z b l x) := by
  rw [insertion, pairing]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hσ : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ :=
    funext fun u => congrArg σ (zero_add u)
  simp only [hσ, Function.comp_apply, spin_apply, spinWord]

theorem ends_injective {y : Config 2 n} (hy : y ∈ band n J) (hh : 0 < h₀)
    (hJ : (J : ℝ) * h₀ < 1) (i : Fin 3) : Function.Injective
      (Fin.cons ((0 : Point 2) - h₀ • axis i) (Fin.cons ((0 : Point 2) + h₀ • axis i) y)) := by
  have hn : ‖h₀ • (axis i : Point 2)‖ = h₀ := by
    rw [norm_smul, Real.norm_of_nonneg hh.le, axis, Pi.norm_single, norm_one, mul_one]
  have hd (j : Fin n) (v : Point 2) (hv : ‖v‖ = h₀) : v ≠ y j := by
    intro he
    have hb := hy.2 0 j.succ (Fin.succ_ne_zero j).symm
    change 1 ≤ (J : ℝ) * dist (0 : Point 2) (y j) at hb
    rw [← he, dist_zero_left, hv] at hb
    exact hJ.not_ge hb
  have hi := (Fin.cons_injective_iff.mp (band_distinct hy)).2
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_, hi⟩⟩
  · rintro ⟨j, hj⟩
    revert hj
    refine Fin.cases (fun hj => ?_) (fun j hj => ?_) j
    · simp only [Fin.cons_zero, zero_add, zero_sub] at hj
      have hs := congrArg norm (self_eq_neg.mp hj)
      rw [hn, norm_zero] at hs
      exact hh.ne' hs
    · exact hd j _ (by rw [zero_sub, norm_neg, hn]) hj.symm
  · rintro ⟨j, hj⟩
    exact hd j _ (by rw [zero_add, hn]) hj.symm

/-- One word at all comparable scales, for a fixed large ratio m. -/
theorem word_quiet (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hA : SingleAgrees ν z G) (hG : ExtendsSpin K G) (i : Fin 3) (l : Fin n → Fin 2)
    (hJ : 1 ≤ J) (hm : J * J < m)
    (hd : ∀ h, 0 < h → h ≤ (J : ℝ) / m → ∀ y ∈ band n J,
      (J : ℝ) ^ 2 * |defect G Δ B i h l y| < δ) :
    ∀ᶠ q : ℕ in atTop, ∀ k, k ≤ J * (m * q) → m * q ≤ J * k → ∀ x : Fin n → Site,
      position (mesh k) ∘ x ∈ band n J →
        |pairing ν ((((m * q : ℕ) : ℝ) ^ 2) • error ν B i q) (spinWord z (mesh k) l x)| ≤ δ := by
  have hm0 : 0 < m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  by_contra hn
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp hn).and_eventually (eventually_ge_atTop 1))
  have hq (j : ℕ) := (hbad j).2
  have hbad' := fun j => (hbad j).1
  push Not at hbad'
  choose k hk₁ hk₂ x hx hlt using hbad'
  have hkpos (j : ℕ) : 0 < k j := by
    by_contra h0
    have := hk₂ j
    rw [Nat.eq_zero_of_not_pos h0, mul_zero] at this
    exact absurd (Nat.mul_pos hm0 (hq j)) (by omega)
  have hkR (j : ℕ) : (0 : ℝ) < k j := by exact_mod_cast hkpos j
  let r (j : ℕ) : ℝ := (φ j : ℝ) / k j
  have hr (j : ℕ) : r j ∈ Set.Icc (1 / (J * m) : ℝ) (J / m) := by
    have h₁ : (k j : ℝ) ≤ J * (m * φ j) := by exact_mod_cast hk₁ j
    have h₂ : (m : ℝ) * φ j ≤ J * k j := by exact_mod_cast hk₂ j
    refine ⟨?_, ?_⟩
    · rw [div_le_div_iff₀ (by positivity) (hkR j)]
      linarith
    · rw [div_le_div_iff₀ (hkR j) hmR]
      linarith
  obtain ⟨⟨h₀, y⟩, ⟨hh, hy⟩, ψ, hψ, hlim⟩ :=
    ((isCompact_Icc (a := (1 / (J * m) : ℝ)) (b := J / m)).prod (band_compact n J)).tendsto_subseq
      (x := fun j => (r j, position (mesh (k j)) ∘ x j)) fun j => ⟨hr j, hx j⟩
  have hrl : Tendsto (r ∘ ψ) atTop (𝓝 h₀) := (continuous_fst.tendsto _).comp hlim
  have hyl : Tendsto (fun j => position (mesh (k (ψ j))) ∘ x (ψ j)) atTop (𝓝 y) :=
    (continuous_snd.tendsto _).comp hlim
  have hh₀ : 0 < h₀ := (show (0 : ℝ) < 1 / (J * m) by positivity).trans_le hh.1
  have hkt : Tendsto (k ∘ ψ) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun N => ?_
    refine ⟨J * N, fun j hj => ?_⟩
    have h₁ : j ≤ φ (ψ j) := (hψ.id_le j).trans (hφ.id_le _)
    have h₂ := hk₂ (ψ j)
    have h₃ : φ (ψ j) ≤ m * φ (ψ j) := Nat.le_mul_of_pos_left _ hm0
    exact Nat.le_of_mul_le_mul_left ((hj.trans h₁).trans (h₃.trans h₂)) hJ
  have ha : Vanishing (mesh ∘ k ∘ ψ) := mesh_vanishing.comp hkt
  have hp : Tendsto (fun j => ((mesh ∘ k ∘ ψ) j).val * ((φ (ψ j) : ℕ) : ℝ)) atTop (𝓝 h₀) := by
    refine hrl.congr fun j => ?_
    simp only [Function.comp_apply, mesh_val (hkpos _), r]
    rw [div_eq_inv_mul]
  have hsmall : (J : ℝ) * h₀ < 1 := by
    refine (mul_le_mul_of_nonneg_left hh.2 hJR.le).trans_lt ?_
    rw [mul_div_assoc', div_lt_one hmR]
    exact_mod_cast hm
  have hl := error_tendsto hν hS h ht hA hG ha hh₀ hp i l (B := B) (band_distinct hy)
    (ends_injective hy hh₀ hsmall i) hyl
  have he := (hl.abs.const_mul ((J : ℝ) ^ 2)).eventually_lt_const (hd h₀ hh₀ hh.2 y hy)
  obtain ⟨j, hj⟩ := he.exists
  refine (hlt (ψ j)).not_ge (le_trans ?_ hj.le)
  have hratio : ((m * φ (ψ j) : ℕ) : ℝ) ^ 2 ≤ (J : ℝ) ^ 2 * (k (ψ j) : ℝ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk₂ (ψ j)) 2
  rw [insertion_pairing, pairing_smul, abs_mul, abs_mul,
    abs_of_nonneg (sq_nonneg ((m * φ (ψ j) : ℕ) : ℝ)),
    abs_of_nonneg (sq_nonneg ((mesh ∘ k ∘ ψ) j).val⁻¹), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  simpa only [Function.comp_apply, mesh_val (hkpos _), inv_inv] using hratio

/-- All tests of bounded complexity, once the ratio is large enough. -/
theorem error_quiet (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hA : SingleAgrees ν z G) (hG : ExtendsSpin K G)
    (hU : Multiple.HasUniformSplitting G Δ B) (i : Fin 3) (J : ℕ) (hJ : 1 ≤ J) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m, N ≤ m → ∀ᶠ q : ℕ in atTop,
      Quiet ν (magneticTests z) J (m * q) ((((m * q : ℕ) : ℝ) ^ 2) • error ν B i q) δ := by
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  let e := δ / (2 * (J : ℝ) ^ 2)
  have he : 0 < e := by unfold e; positivity
  have hs : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ n ∈ Set.Iic J, ∀ (l : Fin n → Fin 2), ∀ y ∈ band n J,
      |defect G Δ B i h l y| ≤ e :=
    (eventually_all_finite (Set.finite_Iic J)).mpr fun n _ =>
      eventually_all.mpr fun l => defect_small hU i J he l
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨N, hN⟩ := exists_nat_gt ((J : ℝ) / η)
  refine ⟨N + J * J + 1, fun m hm => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hle : (J : ℝ) / m < η := by
    rw [div_lt_iff₀ hmR]
    have h₁ : (N : ℝ) ≤ m := by exact_mod_cast (by omega : N ≤ m)
    exact ((div_lt_iff₀ hη).mp hN).trans_le (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left h₁ (le_of_lt hη))
  have hw : ∀ᶠ q : ℕ in atTop, ∀ n ∈ Set.Iic J, ∀ (l : Fin n → Fin 2), ∀ k, k ≤ J * (m * q) →
      m * q ≤ J * k → ∀ x : Fin n → Site, position (mesh k) ∘ x ∈ band n J →
        |pairing ν ((((m * q : ℕ) : ℝ) ^ 2) • error ν B i q) (spinWord z (mesh k) l x)| ≤ δ := by
    refine (eventually_all_finite (Set.finite_Iic J)).mpr fun n hn =>
      eventually_all.mpr fun l => ?_
    refine word_quiet hν hS h ht hA hG i l hJ (by omega) fun h₀ h₁ h₂ y hy => ?_
    have hb := hs ⟨h₁, h₂.trans_lt hle⟩ n hn l y hy
    calc
      _ ≤ (J : ℝ) ^ 2 * e := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = δ / 2 := by unfold e; field_simp
      _ < δ := half_lt_self hδ
  filter_upwards [hw] with q hq b hb k hk₁ hk₂ F hF
  obtain ⟨n, hn, l, x, hx, rfl⟩ := hF
  exact hq n (hn.trans hb) l k hk₁ hk₂ x (Gap.band_mono hb hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end
