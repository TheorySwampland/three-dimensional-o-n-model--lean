module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectrum.Rate
public import ONModel3D.StatisticalMechanics.Stiffness.Merge.Bulk

/-! Conditions under which zero is a limit point of the curvatures at
transverse frequencies: vanishing curvature at low frequencies in large
volumes, or vanishing pressure increase of small rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum

open Filter
open FixedCenter.Large (stiffness side bulkRate rate dvd_side)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {p q : Fin N}

/-- Zero is a limit point of the curvatures at transverse frequencies on
arbitrarily large prisms. -/
def IsSoft (β : ℝ) (p q : Fin N) : Prop := ∀ ε : ℝ, 0 < ε → ∃ d : ℕ, 2 ≤ d ∧
  ∃ᶠ z : ℕ × ℕ in atTop, stiffness β p q (side z.1) (side z.2) d ≤ ε

/-- Long prisms over large sections are frequent among all large prisms. -/
theorem frequently_of_section {P : ℕ → ℕ → Prop} (h : ∀ᶠ k in atTop, ∀ᶠ m in atTop, P m k) :
    ∃ᶠ z : ℕ × ℕ in atTop, P z.1 z.2 := by
  rw [frequently_atTop]
  rintro ⟨a, b⟩
  obtain ⟨k, h1, h2⟩ := (h.and (eventually_ge_atTop b)).exists
  obtain ⟨m, h3, h4⟩ := (h1.and (eventually_ge_atTop a)).exists
  exact ⟨(m, k), ⟨h4, h2⟩, h3⟩

/-- A small pressure increase of one rotation makes the curvature small at all
sufficiently low frequencies. -/
theorem exists_stiffness_le (hβ : 0 ≤ β) (hpq : p ≠ q) {t ε : ℝ} (h0 : 0 < t) (h1 : t ≤ 1)
    (hε : 0 < ε) : ∃ d : ℕ, 2 ≤ d ∧ ∀ᶠ k in atTop, ∀ᶠ m in atTop,
      stiffness β p q (side m) (side k) d ≤ bulkRate β p q t + ε := by
  let d := ⌈24 * β / (ε * t ^ 2)⌉₊ + 2
  have hd : 2 ≤ d := Nat.le_add_left _ _
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hb : 8 * β / (d * t ^ 2) ≤ ε / 3 := by
    have h3 : 24 * β / (ε * t ^ 2) ≤ d :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2)
    rw [div_le_iff₀ (by positivity)] at h3
    rw [div_le_iff₀ (by positivity)]
    linarith only [h3]
  have hk : ∀ᶠ k in atTop, rate β p q (side k) t < bulkRate β p q t + ε / 3 :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (by positivity))
      ((FixedCenter.Large.Charge.rateBounded hβ hpq).isBounded h0 h1)
  refine ⟨d, hd, ?_⟩
  filter_upwards [hk, dvd_side (by omega : 0 < d)] with k h3 h4
  filter_upwards [eventually_stiffness_le_rate hβ hpq hd h4 h0.ne' (by positivity : 0 < ε / 3)]
    with m h5
  linarith only [h3, h5, hb]

theorem isSoft_of_bulkRate (hβ : 0 ≤ β) (hpq : p ≠ q)
    (hs : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ bulkRate β p q t ≤ ε) : IsSoft β p q := by
  intro ε hε
  obtain ⟨t, h0, h1, h2⟩ := hs (ε / 2) (half_pos hε)
  obtain ⟨d, hd, h⟩ := exists_stiffness_le hβ hpq h0 h1 (half_pos hε)
  refine ⟨d, hd, (frequently_of_section h).mono fun z hz => ?_⟩
  linarith only [h2, hz]

/-- The pressure increases vanish for small rotations. -/
theorem isSoft_of_tendsto_bulkRate (hβ : 0 ≤ β) (hpq : p ≠ q)
    (hs : Tendsto (bulkRate β p q) (𝓝[>] 0) (𝓝 0)) : IsSoft β p q :=
  isSoft_of_bulkRate hβ hpq fun ε hε => by
    obtain ⟨t, h2, h3⟩ := ((hs.eventually (gt_mem_nhds hε)).and
      (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨t, h3.1, h3.2, h2.le⟩

/-- The curvatures of large volumes vanish at low frequencies. -/
theorem isSoft_of_tendsto_bulkStiffness (hβ : 0 ≤ β) (hpq : p ≠ q)
    (hs : Tendsto (Merge.bulkStiffness β p q) atTop (𝓝 0)) : IsSoft β p q := by
  intro ε hε
  obtain ⟨d, h1, hd⟩ := ((hs.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 2)).exists
  refine ⟨d, hd, (frequently_of_section
    (Merge.eventually_stiffness_lt hβ hpq h1)).mono fun z hz => le_of_lt ?_⟩
  exact hz

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectrum
end
