module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse.Excess

/-! Uniform integrability of the resampled heat bond in the free
observation cube. The bound comes from a smaller interior wall, so
no inverse comparison of arbitrary signed observables is needed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Displacement.Report (wall)
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {k : ℕ} {C a ε : ℝ}

theorem sixth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (hc : 0 < C) (hf : Dose.Transport.Flow ν k C)
    (ha : 0 < a) :
    ∃ L > (0:ℝ), ∀ᶠ n : ℕ in atTop, normMoment ⌊a * (n:ℝ)⌋₊ 6
      (fun σ => -(Unit.p ν n)⁻¹ * Bond.wall ν (Bond.width a n) 0 σ) ≤ L := by
  obtain ⟨b,A,B,M,hA,hM,h⟩ := chosen hν hS hp hb hc hf ha
  refine ⟨A*M,mul_pos hA.pos hM,?_⟩
  filter_upwards [h] with n hn
  obtain ⟨m,hm,hr,hX,hg⟩ := hn
  have hm₀ : 0 < m := by have := hA.lower; omega
  obtain ⟨hl,hu⟩ := geometry ha hm₀ hr
  rw [← projection]
  exact (projected hA hm (by omega) hX hl hu).trans
    (mul_le_mul_of_nonneg_left hg hA.pos.le)

theorem square (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (hc : 0 < C) (hf : Dose.Transport.Flow ν k C)
    (ha : 0 < a) :
    ∃ L > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ _hn : 0 < n,
      (∫ σ, |-(Unit.p ν n)⁻¹ * Bond.wall ν (Bond.width a n) 0 σ|^2
        ∂(freeCube ⌊a * (n:ℝ)⌋₊).toMeasure) ≤ L := by
  obtain ⟨L,hL,h⟩ := sixth hν hS hp hb hc hf ha
  refine ⟨1+L,by positivity,?_⟩
  filter_upwards [h] with n hn _
  exact (square_le (continuous_const.mul (Bond.wall ν (Bond.width a n) 0).continuous) _).trans
    (add_le_add_right hn _)

theorem tail (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (hc : 0 < C) (hf : Dose.Transport.Flow ν k C)
    (ha : 0 < a) (hε : 0 < ε) :
    ∃ T > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ _hn : 0 < n,
      (∫ σ, max (|-(Unit.p ν n)⁻¹ * Bond.wall ν (Bond.width a n) 0 σ| - T) 0
        ∂(freeCube ⌊a * (n:ℝ)⌋₊).toMeasure) ≤ ε := by
  obtain ⟨L,hL,h⟩ := square hν hS hp hb hc hf ha
  have hT := div_pos hL hε
  refine ⟨L/ε,hT,?_⟩
  filter_upwards [h] with n hn ht
  refine (excess_le (continuous_const.mul (Bond.wall ν (Bond.width a n) 0).continuous)
    _ hT).trans ?_
  rw [div_le_iff₀ hT,mul_div_cancel₀ _ hε.ne']
  exact hn ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Reverse
