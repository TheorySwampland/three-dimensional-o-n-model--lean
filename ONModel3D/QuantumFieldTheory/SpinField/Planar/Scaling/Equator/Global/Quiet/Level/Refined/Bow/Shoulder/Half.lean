module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Round

/-! Near the common endpoint, each half interval has the
polar profile on one side and the initial cap on the other side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Real Set
open Bow.Fan (along across Data)

variable {θ d b r u : ℝ} {x : ℂ}

theorem outer_right (h : Data θ d r) (s : Sector (along x b) (across x b) u) :
    (0 ≤ across x b → (x ∈ upper (θ,r) d b (b+u) ↔ x ∈ polar (θ,r) (r+d))) ∧
    (across x b ≤ 0 → (x ∈ upper (θ,r) d b (b+u) ↔ x ∈ cap (θ,r) d b)) := by
  simp only [Fan.upper_add]
  constructor
  · intro ha
    obtain ⟨v,hv,he⟩ := s.peak ha (norm_nonneg x) (Fan.across_sq x b)
    constructor
    · rintro ⟨t,_,hx⟩
      exact outer_bigger h _ hx
    intro hx
    exact ⟨v,hv,(outer_disk h ((plus_wave x b v).trans he)).mpr hx⟩
  intro ha
  constructor
  · rintro ⟨v,hv,hx⟩
    exact transport h (by rw [plus_wave]; exact s.slope ha v hv) hx
  intro hx
  exact ⟨0,left_mem_Icc.mpr s.angle.1.le,by rwa [add_zero]⟩

theorem outer_left (h : Data θ d r) (s : Sector (along x b) (across x b) u) :
    (across x b ≤ 0 → (x ∈ upper (θ,r) d (b-u) b ↔ x ∈ polar (θ,r) (r+d))) ∧
    (0 ≤ across x b → (x ∈ upper (θ,r) d (b-u) b ↔ x ∈ cap (θ,r) d b)) := by
  simp only [Fan.upper_sub]
  constructor
  · intro ha
    obtain ⟨v,hv,he⟩ := s.flip.peak (neg_nonneg.mpr ha) (norm_nonneg x)
      (by rw [neg_sq]; exact Fan.across_sq x b)
    constructor
    · rintro ⟨t,_,hx⟩
      exact outer_bigger h _ hx
    intro hx
    exact ⟨v,hv,(outer_disk h ((minus_wave x b v).trans he)).mpr hx⟩
  intro ha
  constructor
  · rintro ⟨v,hv,hx⟩
    exact transport h (by rw [minus_wave]; exact s.flip.slope (neg_nonpos.mpr ha) v hv) hx
  intro hx
  exact ⟨0,left_mem_Icc.mpr s.angle.1.le,by rwa [sub_zero]⟩

theorem inner_right (h : Data θ d r) (s : Sector (-along x b) (-across x b) u) :
    (across x b ≤ 0 → (x ∈ lower (θ,r) d b (b+u) ↔ x ∈ polar (θ,r) (r-d))) ∧
    (0 ≤ across x b → (x ∈ lower (θ,r) d b (b+u) ↔ x ∈ cap (θ,r) d b)) := by
  simp only [Fan.lower_add]
  constructor
  · intro ha
    obtain ⟨v,hv,he⟩ := s.peak (neg_nonneg.mpr ha) (norm_nonneg x)
      (by rw [neg_sq,neg_sq]; exact Fan.across_sq x b)
    rw [negate,neg_eq_iff_eq_neg] at he
    exact ⟨fun hx => (inner_disk h ((plus_wave x b v).trans he)).mp (hx v hv),
      fun hx _ _ => inner_smaller h _ hx⟩
  intro ha
  refine ⟨fun hx => by simpa only [add_zero] using hx 0 (left_mem_Icc.mpr s.angle.1.le),
    fun hx v hv => transport h ?_ hx⟩
  rw [plus_wave,← neg_le_neg_iff,← negate]
  exact s.slope (neg_nonpos.mpr ha) v hv

theorem inner_left (h : Data θ d r) (s : Sector (-along x b) (-across x b) u) :
    (0 ≤ across x b → (x ∈ lower (θ,r) d (b-u) b ↔ x ∈ polar (θ,r) (r-d))) ∧
    (across x b ≤ 0 → (x ∈ lower (θ,r) d (b-u) b ↔ x ∈ cap (θ,r) d b)) := by
  simp only [Fan.lower_sub]
  constructor
  · intro ha
    obtain ⟨v,hv,he⟩ := s.flip.peak (by rwa [neg_neg]) (norm_nonneg x)
      (by rw [neg_neg,neg_sq]; exact Fan.across_sq x b)
    rw [negate,neg_eq_iff_eq_neg] at he
    exact ⟨fun hx => (inner_disk h ((minus_wave x b v).trans he)).mp (hx v hv),
      fun hx _ _ => inner_smaller h _ hx⟩
  intro ha
  refine ⟨fun hx => by simpa only [sub_zero] using hx 0 (left_mem_Icc.mpr s.angle.1.le),
    fun hx v hv => transport h ?_ hx⟩
  rw [minus_wave,← neg_le_neg_iff,← negate]
  exact s.flip.slope (by rwa [neg_neg]) v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
