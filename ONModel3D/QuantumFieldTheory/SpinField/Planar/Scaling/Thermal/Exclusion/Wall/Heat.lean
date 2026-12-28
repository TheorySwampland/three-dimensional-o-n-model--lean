module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Entire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Dose
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The centered thermal insertion on precisely the internal bonds of
the weakened ring. Its change of measure agrees with the actual lattice
law, and the band lies outside the near resampling volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall

open Filter MeasureTheory PowerSeries StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Ring (radius)
open Thermal.Ring.Lattice (band state)
open Thermal.Dose (term value source)
open XY.Current (internalBonds mem_internal)

variable {B K n : ℕ} {p : Pair}

/-- Every bond in the actual band appears exactly once. -/
def bonds (B K n : ℕ) : Finset LatticeBond := internalBonds (band K (radius B K n))

def heat (B K : ℕ) (T : ℕ → ℝ) (n : ℕ) (σ : SpinConfiguration 2) : ℝ :=
  let E := Pressure.energy 2 (bonds B K n)
  (readings (XY.freeState betaChi) E - E σ) / T n

theorem continuous_heat (B K : ℕ) (T : ℕ → ℝ) (n : ℕ) : Continuous (heat B K T n) :=
  (continuous_const.sub (Pressure.energy 2 (bonds B K n)).continuous).div_const _

theorem Geometry.band_outside (h : Geometry p B K n) :
    (band K (radius B K n) : Set Site) ⊆ (p.A : Set Site)ᶜ := by
  intro x hx hin
  rw [h.near] at hin
  have h₁ := near_box h.collar h.size h.fits h.steps (subset_neighborhood _ hin)
  have h₂ := (Ring.Lattice.mem_band.mp hx).1
  have hr : (0 : ℝ) < radius B K n := Nat.cast_pos.mpr h.fits.radius_pos
  linarith only [Critical.mem_box_norm.mp h₁, h₂, hr]

theorem Geometry.heat_depends (h : Geometry p B K n) (T : ℕ → ℝ) :
    DependsOn (heat B K T n) (p.A : Set Site)ᶜ := by
  intro σ τ he
  simp only [heat, Pressure.energy_apply]
  congr 2
  refine Finset.sum_congr rfl fun e he' => ?_
  obtain ⟨hx, hy⟩ := mem_internal.mp he'
  rw [bondValue_apply, bondValue_apply, he e.1 (h.band_outside hx),
    he (target e) (h.band_outside hy)]

/-- All the vacuum subtractions are collected into one common multiplier. -/
def series (B K : ℕ) (T : ℕ → ℝ) (n : ℕ) (A : PowerSeries ℝ)
    (X : SpinConfiguration 2 → ℝ) : PowerSeries ℝ :=
  A * source (XY.freeState betaChi) (heat B K T n) X

theorem series_zero (B K : ℕ) (T : ℕ → ℝ) (n : ℕ) {A : PowerSeries ℝ}
    (hA : constantCoeff A = 1) : constantCoeff (series B K T n A 1) = 1 := by
  simp only [series, map_mul, hA, Thermal.Dose.source_zero, Pi.one_apply, integral_const,
    probReal_univ, one_smul, mul_one]

theorem Geometry.series_front (h : Geometry p B K n) (T : ℕ → ℝ) (A : PowerSeries ℝ) :
    series B K T n A p.front = series B K T n A p.X := by
  unfold series
  apply congrArg (A * ·)
  ext k
  rw [source, source, coeff_mk, coeff_mk]
  have hd : DependsOn (fun σ => heat B K T n σ ^ k) (p.A : Set Site)ᶜ :=
    fun _ _ he => congrArg (· ^ k) (h.heat_depends T he)
  have hc := (continuous_heat B K T n).pow k
  have he := pull p.X hc.measurable hd (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp_rw [mul_comm (heat _ _ _ _ _ ^ k)]
  exact congrArg (· / (k.factorial : ℝ)) he.symm

variable {T : ℕ → ℝ} {q : ℝ} {A : PowerSeries ℝ}

private theorem lattice_ratio (X : Observable)
    (hn : Summable (term (series B K T n A X) q))
    (hd : Summable (term (series B K T n A 1) q))
    (h0 : value (series B K T n A 1) q ≠ 0) :
    (∫ σ, X σ ∂(state K (radius B K n) (temperature betaChi T n q)).toMeasure) =
      value (series B K T n A X) q / value (series B K T n A 1) q := by
  let E := Pressure.energy 2 (bonds B K n)
  let z := Real.exp (q * (readings (XY.freeState betaChi) E / T n))
  have hz : 0 < z := Real.exp_pos _
  let S := Ring.Lattice.shift K (radius B K n) (temperature betaChi T n q)
  have he (σ : SpinConfiguration 2) : Real.exp (q * heat B K T n σ) = z * Real.exp (S σ) := by
    simp only [heat, z, E, S, bonds, Ring.Lattice.shift, temperature, Pressure.energy_apply,
      bondValue_apply, XY.inner_eq, ← Real.exp_add, ← Finset.mul_sum]
    congr 1
    ring
  have h := Thermal.Dose.quotient (continuous_heat B K T n) X.continuous hn hd h0
  rw [OrderedPhase.Longitudinal.integral_reweight] at h
  simp_rw [he, mul_left_comm (X _) z, integral_const_mul, mul_div_mul_left _ _ hz.ne'] at h
  refine Eq.trans ?_ h
  rw [state, ProbabilityMeasure.coe_mk, integral_tilted, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only [S]
  rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm]

/-- The physical spin marginal suffices. At no point is the geometry of
the auxiliary bond sampling changed in this quotient. -/
theorem Geometry.read_eq (h : Geometry p B K n) {Ω : Type*} [MeasurableSpace Ω]
    {v : Belt Ω B K} {b d : ℝ} {f : Frame Ω} (hp : f.pair = p)
    (hm : (heated v T n q).toMeasure.map v.spin =
      (state K (radius B K n) (temperature betaChi T n q)).toMeasure)
    (hn : Summable (term (series B K T n A p.X) q))
    (hd : Summable (term (series B K T n A 1) q))
    (h0 : value (series B K T n A 1) q ≠ 0) :
    (f.trial v n b d).read v.spin (heated v T n q) false =
      nearScale B K d * (value (series B K T n A p.X) q / value (series B K T n A 1) q) := by
  subst p
  change (∫ ω, nearScale B K d * f.pair.front (v.spin ω) ∂(heated v T n q).toMeasure) = _
  rw [integral_const_mul, ← integral_map v.measurable.aemeasurable
    f.pair.front.continuous.aestronglyMeasurable, hm, ← h.series_front T A]
  exact congrArg (nearScale B K d * ·) (lattice_ratio f.pair.front
    (by rwa [h.series_front]) hd h0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall
