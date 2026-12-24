module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Variation
public import ONModel3D.StatisticalMechanics.Stiffness.Generator.Unit
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Torus

/-! At zero magnetization the twist form of a coordinate rotation is the
lattice curvature of the isotropic state. The curvature at a transverse
frequency on large periodic prisms is therefore at least the response
coefficient, for every frequency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open Filter MeasureTheory Twist PhaseDiagram
open FixedCenter.Large (stiffness side latticeCurvature torusCurvature)
open FixedCenter.Large.Spectrum (Table energy lift form kernel time_bound bondCurrent bondContact
  push sideMap)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β r ε : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {p q : Fin N}

theorem isPhase_isotropic (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) :
    IsPhase β ν ∧ ν = isotropicState N β := by
  refine ⟨⟨ht, hg, ?_⟩, stationary_eq_isotropic_of_zero hβ hz ht hg⟩
  refine le_antisymm ?_ (hz.trans_le (norm_nonneg _))
  exact norm_magnetization_le ht hg

/-- The kernel of the lattice curvature is the twist of the coordinate rotation. -/
theorem kernel_eq (hpq : p ≠ q) (e f : Site × Fin 3) :
    kernel β p q e f = twist β (isotropicState N β) (basicRotation p q) (basicRotation p q)
      e.2 f.2 (f.1 - e.1) := by
  have ht := (isotropicState_spec N β).1
  have hc (x : Site × Fin 3) (σ : SpinConfiguration N) :
      current β (basicRotation p q) x.2 x.1 σ = β * bondCurrent p q x σ := by
    rw [current, inner_basicRotation_left]
    rfl
  have h1 : β ^ 2 * ∫ σ, bondCurrent p q e σ * bondCurrent p q f σ
      ∂(isotropicState N β).toMeasure = Ward.pairing β (isotropicState N β) (basicRotation p q)
        (basicRotation p q) e.2 f.2 (f.1 - e.1) := by
    rw [← Ward.integral_currents ht, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [hc]
    ring
  have h2 : β * ∫ σ, bondContact p q e σ ∂(isotropicState N β).toMeasure =
      Ward.contact β (isotropicState N β) (basicRotation p q) (basicRotation p q) e.2 := by
    rw [← Ward.integral_contact ht e.2 e.1]
    simp only [inner_basicRotation hpq]
    rfl
  have h3 : e = f ↔ e.2 = f.2 ∧ f.1 - e.1 = 0 := by
    rw [Prod.ext_iff, sub_eq_zero, and_comm, eq_comm (a := e.1)]
  rw [kernel, h1, h2, Ward.twist_eq]
  simp only [h3]
  ring_nf

theorem form_eq (hpq : p ≠ q) (a : Table) :
    form β p q a a = tableForm β (isotropicState N β) (basicRotation p q) a := by
  rw [FixedCenter.Large.Spectrum.form_apply, tableForm, Finsupp.sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [kernel_eq hpq]
  ring

/-- The lattice curvature on a wide box which is much longer in the first
direction is at least the response coefficient per site. -/
theorem box_curvature (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (h : HasResponse β ν (basicRotation p q) (basicRotation p q) r) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ L : ℕ, 0 < L ∧ ∀ l t : ℕ, L ≤ l → A * l ≤ t →
      (r - ε) * (t * l ^ 2) ≤ latticeCurvature β p q (lift 0 (boxTable t l)) := by
  obtain ⟨hν, rfl⟩ := isPhase_isotropic hβ hz ht hg
  obtain ⟨A, hA, L, hL, hb⟩ := box_response hβ hν (basicRotation_skew p q) h hε
  refine ⟨A, hA, L, hL, fun l t hl ht => (hb l t hl ht).trans_eq ?_⟩
  rw [← form_eq hpq, FixedCenter.Large.Spectrum.form_self]

/-- The same bound for the curvature on all large periodic prisms. -/
theorem box_torusCurvature (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (h : HasResponse β ν (basicRotation p q) (basicRotation p q) r) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∃ L : ℕ, 0 < L ∧ ∀ l t : ℕ, L ≤ l → A * l ≤ t → ∀ᶠ z : ℕ × ℕ in atTop,
      (r - ε) * (t * l ^ 2) ≤
        torusCurvature β (sideMap z) p q (push (sideMap z) (lift 0 (boxTable t l))) := by
  obtain ⟨A, hA, L, hL, hb⟩ := box_curvature hβ hz ht hg hpq h (half_pos hε)
  refine ⟨A, hA, L, hL, fun l t hl ht' => ?_⟩
  rcases (Nat.zero_le t).eq_or_lt with h0 | h0
  · refine .of_forall fun z => ?_
    rw [← h0, Nat.cast_zero, zero_mul, mul_zero]
    exact FixedCenter.Large.Plane.torusCurvature_nonneg hβ.le hpq _ _
  have hl0 : 0 < l := hL.trans_le hl
  have hV : (0:ℝ) < t * l ^ 2 := by positivity
  have hc := FixedCenter.Large.Spectrum.tendsto_curvature hβ hz (i := p) (j := q)
    (lift 0 (boxTable t l))
  filter_upwards [hc.eventually (lt_mem_nhds (show (r - ε) * (t * l ^ 2) <
    latticeCurvature β p q (lift 0 (boxTable t l)) by
      nlinarith only [hb l t hl ht', mul_pos hε hV]))] with z h1
  exact h1.le

/-- The curvature of every transverse frequency on large prisms is at least
the response coefficient of the infinite state. -/
theorem response_le_stiffness (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant ν) (hg : IsGibbsState β ν) (hpq : p ≠ q)
    (h : HasResponse β ν (basicRotation p q) (basicRotation p q) r) {d : ℕ} (hd : 2 ≤ d)
    (hε : 0 < ε) : ∀ᶠ z : ℕ × ℕ in atTop, r - ε ≤ stiffness β p q (side z.1) (side z.2) d := by
  obtain ⟨hν, he⟩ := isPhase_isotropic hβ hz ht hg
  obtain ⟨A, hA, L, hL, hb⟩ := box_response hβ hν (basicRotation_skew p q) h
    (by positivity : 0 < ε / 3)
  let l := max L ⌈12 * β * d / ε⌉₊
  let t := ⌈A * l⌉₊
  have hl : 0 < l := hL.trans_le (le_max_left _ _)
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  have ht0 : (0:ℝ) < t := (mul_pos hA hl').trans_le (Nat.le_ceil _)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have h1 := hb l t (le_max_left _ _) (Nat.le_ceil _)
  rw [he, ← form_eq hpq] at h1
  have hV : (0:ℝ) < t * l ^ 2 := by positivity
  have hs := time_bound (fun _ a => FixedCenter.Large.Plane.torusCurvature_nonneg hβ.le hpq _ a)
    hβ hz hpq hd (boxTable t l) (by positivity : 0 < ε / 3 * (t * l ^ 2))
  filter_upwards [hs] with z hz'
  rw [energy_boxTable] at hz'
  have h2 : β * (FixedCenter.Large.Spectrum.variation 1 2 d (boxTable t l) / d) ≤
      ε / 3 * (t * l ^ 2) := by
    have h3 : FixedCenter.Large.Spectrum.variation 1 2 d (boxTable t l) / d ≤ 4 * d * (t * l) := by
      rw [div_le_iff₀ hd']
      exact (variation_boxTable t l d).trans_eq (by ring)
    refine (mul_le_mul_of_nonneg_left h3 hβ.le).trans ?_
    have h4 : 12 * β * d / ε ≤ l :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    rw [div_le_iff₀ hε] at h4
    have h5 := mul_le_mul_of_nonneg_right h4 (by positivity : (0:ℝ) ≤ t * l / 3)
    linarith only [h5]
  refine le_of_mul_le_mul_right ?_ hV
  linarith only [h1, hz', h2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
