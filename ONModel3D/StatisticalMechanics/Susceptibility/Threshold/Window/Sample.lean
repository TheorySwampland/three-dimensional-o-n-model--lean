module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Moment
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Unit

/-! The actual probe normalization and simultaneous positive coordinate
differences, uniformly on each sufficiently large free graph or on the
full lattice. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window

open QuantumFieldTheory.SpinField Critical Planar.Scaling Thermal Synchronous
open PhaseDiagram Filter
open NonGaussian (betaChi)
open NonGaussian.Threshold (boxDensity boxDensity_pos free_boundary)
open Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Far (unit unit_nonneg)
open Smooth (cost)
open Response.Window (side)

variable {S : LatticeFamily} {f : RealTest} {H : Infrared.Dipole} {d s p : ℕ}
    {μ ν : Law} {Λ : Finset Site} {β K : ℝ}

theorem sample_moment [NonGaussian.IsBoundaryPhase β] (hS : IsRawField S)
    (hH : H.Admissible) (hd : Fits H d) (hp : 0 < p) (hs : 0 < s) (hK : 0 ≤ K)
    {z : Spacing → Spacing}
    (hz : (z (reciprocal s hs)).val^2 * boxDensity (XY.freeState β) s ≤ K)
    (hμ : μ = XY.freeLaw β Λ ∨ μ = XY.freeState β) (hΛ : box (side d s) ⊆ Λ)
    (I : List (Fin 3)) (hI : I.length ≤ 1) :
    (s:ℝ)^I.length * cost μ.toMeasure hp (diff I (Infrared.sample hS z (reciprocal s hs) H)) ≤
      cap d p (envelope H) K := by
  cases I with
  | nil =>
    rw [List.length_nil, pow_zero, one_mul, diff_nil, on_box hS z hs hH hd]
    exact moment hp hs (envelope_nonneg H) hK hz hμ hΛ fun t _ => price_le z hs H t
  | cons i I =>
    have h : I = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hI; omega)
    subst I
    rw [List.length_cons, List.length_nil, pow_one,
      ← Real.norm_of_nonneg (Nat.cast_nonneg s), ← map_smul_eq_mul, slope_eq hS z hs hH hd]
    exact moment hp hs (envelope_nonneg H) hK hz hμ hΛ fun t _ => slope_le z hs H i t

theorem probe (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0) :
    ∃ K > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ hs : 0 < s,
      (probeUnit ν S f (reciprocal s hs)).val^2 * boxDensity (XY.freeState betaChi) s ≤ K := by
  obtain ⟨D, hD, h⟩ := Heated.Exterior.Spin.shell_bound hν hS hf zero_lt_one
  refine ⟨D^2, by positivity, ?_⟩
  filter_upwards [h] with s h hs
  have he := h hs
  rw [one_mul, Nat.floor_natCast] at he
  have hw := pow_le_pow_left₀ (mul_nonneg (probeUnit ν S f (reciprocal s hs)).property.le
    (unit_nonneg ν s)) he 2
  rw [mul_pow, unit, Real.sq_sqrt (boxDensity_pos hν hs).le] at hw
  rwa [← free_unique hν free_boundary]

theorem sample_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hH : H.Admissible) (p : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℕ in atTop, ∀ hs : 0 < s, ∀ I : List (Fin 3), I.length ≤ 1 →
      (s:ℝ)^I.length * cost ν.toMeasure hp
        (diff I (Infrared.sample hS (probeUnit ν S f) (reciprocal s hs) H)) ≤ C := by
  obtain ⟨d, hd⟩ := fits hH
  obtain ⟨K, hK, hz⟩ := probe hν hS hf
  refine ⟨cap d p (envelope H) K, cap_pos d p (envelope_nonneg _) hK.le, ?_⟩
  filter_upwards [hz] with s h hs
  exact sample_moment hS hH hd hp hs hK.le (h hs)
    (.inr (free_unique hν free_boundary)) (Finset.Subset.refl _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window
