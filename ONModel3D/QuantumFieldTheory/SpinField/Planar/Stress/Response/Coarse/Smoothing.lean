module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Ward

/-! Removal of the two magnetic smoothings at fixed report spacing.
The power saved is uniform as the spacing is then taken to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Smoothing


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {U : Network} {A : ℝ}

/-- A one-site second moment bound with the lattice limit taken first. -/
def Moment (ν : ProbabilityMeasure (SpinConfiguration 2)) (U : Network) (A : ℝ) : Prop :=
  ∃ D q : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
    OriginBound ν (Mesh.physical U (fun _ => h) A n) (D * h⁻¹ ^ 3 * depth A h ^ q)

theorem Moment.response_error (hQ : Moment ν U A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (u : Test) :
    Error (fun h n => response ν z (Mesh.physical U (fun _ => h) A) n u h -
      Cell.response ν z (Mesh.physical U (fun _ => h) A) n u) := by
  obtain ⟨D, q, hD, hd⟩ := hQ
  obtain ⟨E, hE, he⟩ := pair_error hν hS hl u.compact_left u.compact_right
  have hA := strain_isWindow (velocity_compact u.compact_stream)
  obtain ⟨R, hR, hmass⟩ := bounded_mass hA
  refine ⟨R * D * E, 4/2, by positivity, by norm_num, ?_⟩
  filter_upwards [hd, positive, small, absorb (by norm_num : 0 < (4:ℝ)) A q]
    with h hh hp hu hmul
  filter_upwards [he, hh] with n hn hm
  let B := D * h⁻¹ ^ 3 * depth A h ^ q
  have hb : 0 ≤ B := (Real.sqrt_nonneg _).trans (hm 0 0).2
  have hc := pair_continuous hS z (mesh n) u.compact_left u.compact_right
  rw [← response_zero]
  refine (evaluate_error hν hm hA (mesh n) (hc h) (hc 0)).trans ?_
  have ht := hn h (by rwa [abs_of_pos hp])
  refine (mul_le_mul (hmass n) (mul_le_mul_of_nonneg_left ht hb)
    (mul_nonneg hb (Real.sqrt_nonneg _)) hR.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hmul (by positivity))
  rw [abs_of_pos hp, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  unfold B
  apply le_of_eq
  field_simp

theorem variation_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (u : Test) :
    Error (fun h n => translation ν z (mesh n) u h - Cell.translation ν z (mesh n) u) := by
  obtain ⟨C, hC, hb⟩ := translation_error hν hS hl u
  refine ⟨C+1, 7, by positivity, by norm_num, ?_⟩
  filter_upwards [positive, small] with h hp hs
  filter_upwards [hb] with n hn
  refine (hn h (by rwa [abs_of_pos hp])).trans ?_
  rw [abs_of_pos hp, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse
end
