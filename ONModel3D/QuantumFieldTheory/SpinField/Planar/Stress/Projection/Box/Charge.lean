module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeCompare
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Free

/-!
# Deleting bonds in a magnetic word

A Cartesian spin word expands into one character for each assignment
of signs to its legs. Each finite-volume character, with its phase
chosen to realize the norm, is bounded by the real part of the same
infinite-volume character. All zero-component legs have positive
coefficients in this expansion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.AngularCharge
open scoped ComplexConjugate

namespace ContactGrid

variable {ν out : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site}
    {n : ℕ} {x : Fin n → Site}

theorem point_coord (s : Spin 2) :
    (XY.point s : ℂ) = Critical.Charge.coord 0 1 s := by
  apply Complex.ext
  · simpa [XY.re, Critical.Charge.coord] using Residence.re_point s
  · simpa [XY.im, Critical.Charge.coord] using Harmonic.Magnetic.im_point s

theorem aligned_exterior : XY.aligned = exterior 0 := by
  funext x
  apply XY.point.injective
  apply Circle.ext
  simp [XY.aligned, point_coord, Critical.Charge.coord, exterior, EuclideanSpace.single]
  erw [PiLp.single_eq_same, PiLp.single_eq_of_ne]
  · simp
  · change (1 : Fin 2) ≠ 0
    decide

private def mode (x : Site) (b : Bool) (σ : SpinConfiguration 2) : ℂ :=
  if b then XY.point (σ x) else conj (XY.point (σ x) : ℂ)

private theorem mode_leg (x : Site) (b : Bool) (k : Fin 2) (σ : SpinConfiguration 2) :
    mode x b σ = leg (N := 2) 0 1 k b (σ x) := by
  have h : ∀ k : Fin ((2 : ℕ+).val), k = 0 ∨ k = 1 := by decide
  simp only [mode, leg, point_coord]
  erw [ite_eq_left (h k)]

private theorem continuous_mode (x : Site) (b : Bool) : Continuous (mode x b) := by
  have h : Continuous (fun σ : SpinConfiguration 2 => (XY.point (σ x) : ℂ)) :=
    continuous_subtypeVal.comp (XY.point.continuous.comp (continuous_apply x))
  cases b
  · exact h.star
  · exact h

private theorem mode_character (hx : ∀ i, x i ∈ Λ) (u : Fin n → Bool) :
    ∃ p : XY.Charge ↥Λ, ∀ σ, (∏ i, mode (x i) (u i) σ) = XY.character p σ := by
  let q (i : Fin n) : XY.Charge ↥Λ :=
    if u i then XY.evaluation ⟨x i, hx i⟩ else (XY.evaluation ⟨x i, hx i⟩)⁻¹
  have hq (i : Fin n) (σ) : mode (x i) (u i) σ = XY.character (q i) σ := by
    unfold q mode XY.character
    split
    · rfl
    · exact (Circle.coe_inv_eq_conj _).symm
  refine ⟨∏ i, q i, fun σ => ?_⟩
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact Circle.coe_one.symm
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, hq, XY.character, XY.character,
      XY.character, ContinuousMonoidHom.mul_apply, Circle.coe_mul]

private theorem mode_le (hν : IsFreeBoundaryState betaChi ν)
    (hx : ∀ i, x i ∈ Λ) (u : Fin n → Bool) :
    ‖∫ σ, ∏ i, mode (x i) (u i) σ ∂(XY.freeLaw betaChi Λ).toMeasure‖ ≤
      (∫ σ, ∏ i, mode (x i) (u i) σ ∂ν.toMeasure).re := by
  obtain ⟨p, hp⟩ := mode_character hx u
  obtain ⟨z, hz⟩ := XY.exists_align (XY.moment (XY.freeLaw betaChi Λ) p)
  have hh := XY.readings_le_free_cluster NonGaussian.Threshold.betaChi_pos.le le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (XY.freeState_cluster betaChi) p z
  rw [XY.readings_charge, XY.readings_charge_one, hz, Complex.ofReal_re] at hh
  simp only [hp, free_unique hν NonGaussian.Threshold.free_at_chi]
  exact hh

private theorem mode_expand (k : Fin 2) (x : Site) (σ : SpinConfiguration 2) :
    ((σ x).val k : ℂ) = ∑ b, ((2 : ℂ)⁻¹ * phase (N := 2) 1 k b) * mode x b σ := by
  simp only [mode_leg x _ k, mul_assoc, ← Finset.mul_sum]
  erw [phase_leg_sum (N := 2) 0 1 k (σ x), Complex.ofReal_mul, Complex.ofReal_ofNat,
    inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- A finite free box with any Cartesian labels is dominated by the
unrestricted first-component word. Repeated lattice sites are allowed. -/
theorem spinMoment_volume_le (hν : IsFreeBoundaryState betaChi ν)
    (hx : ∀ i, x i ∈ Λ) (l : Fin n → Fin 2) :
    |spinMoment (N := 2) (volumeLaw betaChi Λ 0 (exterior 0)) l x| ≤
      spinMoment ν (fun _ => 0) x := by
  have hu := integral_expansion (XY.freeLaw betaChi Λ) (fun i => mode (x i))
    (fun _ => continuous_mode _) (fun i b => (2 : ℂ)⁻¹ * phase (N := 2) 1 (l i) b)
    (fun i σ => (σ (x i)).val (l i)) (fun i => mode_expand (l i) (x i))
  have hv := integral_expansion ν (fun i => mode (x i)) (fun _ => continuous_mode _)
    (fun _ b => (2 : ℂ)⁻¹ * phase (N := 2) 1 0 b)
    (fun i σ => (σ (x i)).val 0) (fun i => mode_expand 0 (x i))
  rw [← aligned_exterior]
  change |spinMoment (XY.freeLaw betaChi Λ) l x| ≤ _
  simp only [spinMoment]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hu,
    ← Complex.ofReal_re (∫ σ, ∏ i, (σ (x i)).val 0 ∂ν.toMeasure), hv, Complex.re_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  have he (b : Bool) : phase (N := 2) 1 0 b = 1 := by
    unfold phase
    exact ite_eq_right (by decide)
  have hpow : ((2 : ℂ)⁻¹)^n = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) := by push_cast; rfl
  have hnorm (i : Fin n) :
      ‖(2 : ℂ)⁻¹ * phase (N := 2) 1 (l i) (u i)‖ = (2 : ℝ)⁻¹ := by
    erw [norm_mul, norm_phase (N := 2) 1 (l i), mul_one, norm_inv, Complex.norm_ofNat]
  rw [norm_mul, Complex.norm_prod]
  simp only [he, hnorm, mul_one, Fin.prod_const, hpow, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (mode_le hν hx u) (by positivity)

theorem spinKernel_volume_limit_le (hν : IsFreeBoundaryState betaChi ν)
    {Ω : ℕ → Finset Site}
    (hout : Tendsto (fun j => volumeLaw betaChi (Ω j) 0 (exterior 0)) atTop (𝓝 out))
    (hx : ∀ᶠ j in atTop, ∀ i, x i ∈ Ω j)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2) :
    |spinKernel out z b l x| ≤ spinKernel ν z b (fun _ => 0) x := by
  have hh : |spinMoment out l x| ≤ spinMoment ν (fun _ => 0) x :=
    le_of_tendsto (((continuous_spinMoment (N := 2) l x).tendsto out).comp hout).abs
      (hx.mono fun _ hj => spinMoment_volume_le hν hj l)
  simp only [spinKernel, spinWord, Finset.prod_mul_distrib, integral_const_mul, Fin.prod_const,
    abs_mul, abs_of_nonneg (pow_nonneg (z b).property.le n)]
  exact mul_le_mul_of_nonneg_left hh (pow_nonneg (z b).property.le _)

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
