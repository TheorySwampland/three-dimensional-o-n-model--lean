module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Zoom

/-! A cluster of the heated field in moving units. Its magnetic
dimension and its singlet energy belong to that cluster alone. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

/-- The convergence used in Ir1 (3) and Ir4 (1), along a single row of
physical radii. The two-point function is in the same units as `P`. -/
structure Limit (P : FieldLaw 2) (G d : ℝ → ℝ) (S : ℕ → ℝ) (Q : FieldLaw 2)
    (Δ e : ℝ) : Prop where
  large : Tendsto S atTop atTop
  field : HasFieldLimit atTop (fun i => zoom P G (S i)) Q
  ratio : ∀ t : ℝ, 0 < t → Tendsto (fun i => G (t * S i) / G (S i)) atTop (𝓝 (t^(-2*Δ)))
  energy : Profile d S e

/-- Every divergent sequence admits a subsequence with these readings.
Subsequences from distinct rows need not have the same limiting field. -/
def Compact (P : FieldLaw 2) (G d : ℝ → ℝ) : Prop :=
  ∀ (S : ℕ → ℝ), Tendsto S atTop atTop →
    ∃ (φ : ℕ → ℕ) (Q : FieldLaw 2) (Δ e : ℝ), StrictMono φ ∧ Limit P G d (S ∘ φ) Q Δ e

variable {P Q : FieldLaw 2} {G d : ℝ → ℝ} {S : ℕ → ℝ} {Δ e : ℝ}

theorem Limit.subseq (h : Limit P G d S Q Δ e) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Limit P G d (S ∘ φ) Q Δ e := by
  refine ⟨h.large.comp hφ, ⟨h.field.1.comp hφ, ?_⟩,
    fun t ht => (h.ratio t ht).comp hφ, fun t ht => (h.energy t ht).comp hφ⟩
  intro n f
  obtain ⟨hp, hq, hl⟩ := h.field.2 n f
  exact ⟨hp, fun i => hq (φ i), hl.comp hφ⟩

/-- At fixed relative positions, the normalized covariance on the
original heated field converges to the normalized covariance of `Q`. -/
theorem Limit.pairing (h : Limit P G d S Q Δ e) (hG : ∀ r, 0 < r → 0 < G r)
    (H A : Dipole) {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    Tendsto (fun i => covariance P G H A (t * S i) (u * S i)) atTop
      (𝓝 (covariance Q (fun x => x^(-2*Δ)) H A t u)) := by
  refine (tendsto_covariance_of_tendsto h.field (g := fun i x => G (x * S i) / G (S i))
    (G := fun x => x^(-2*Δ)) H A (h.ratio t ht) (h.ratio u hu)
    (Real.rpow_pos_of_pos ht _).ne' (Real.rpow_pos_of_pos hu _).ne').congr' ?_
  filter_upwards [h.large.eventually_gt_atTop 0] with i hi
  exact covariance_zoom P H A hi (hG _ hi) ht hu

/-- The fixed number of energy factors has a genuine limit, even if
there is no single energy on the whole magnification path. -/
theorem Limit.weighted (h : Limit P G d S Q Δ e) (hG : ∀ r, 0 < r → 0 < G r)
    (H A : Dipole) (k : ℕ) :
    Tendsto (fun i => pair d (covariance P G H A) (S i) k) atTop
      (𝓝 (((2:ℝ)^k)^e * covariance Q (fun x => x^(-2*Δ)) H A 1 (2^k))) := by
  have ht := h.pairing hG H A zero_lt_one (show (0 : ℝ) < 2^k by positivity)
  simp only [one_mul] at ht
  exact (h.energy.weight_limit k).mul ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
