module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Orbit.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite telescope compares the full phase to the two
transverse phases. All error terms are positive readings on a
single panel, so the local estimates add directly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

open Thermal.Exclusion.Wall.Separation.Patch (Valid Spin Reading Dominates)
open Thermal.Exclusion.Wall.Separation (fieldMeasure)

variable (h : Realizes ν S p u M) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hj : Tendsto j l atTop) {Q : ι → Pair} {D : ι → Set Site}

open Thermal.Exclusion (sites mem_sites)
open Sample.Tilt (site cut spacing cut_le_site signal)
open Thermal.Dose.Uniform (phase)

variable {F G : ℕ → Annulus t} {g : Annulus t} {k : Face}

theorem exponential_add (X Y : SpinTest 2) (ω : Field 2) :
    Window.exponential (X+Y) ω = Window.exponential X ω * Window.exponential Y ω := by
  change Complex.exp ((ω (X+Y):ℂ) * Complex.I) = _
  rw [map_add,Complex.ofReal_add,add_mul,Complex.exp_add]
  rfl

private theorem telescope (f : Face → SpinTest 2) (ω : Field 2) (s : Finset Face) :
    ‖Window.exponential (∑ k ∈ s, f k) ω - 1‖ ≤
       ∑ k ∈ s, ‖Window.exponential (f k) ω - 1‖ := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    change ‖Complex.exp ((ω 0:ℂ) * Complex.I) - 1‖ ≤ 0
    simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk,Finset.sum_insert hk,exponential_add,add_comm (‖Window.exponential (f k) ω - 1‖)]
    let a := Window.exponential (f k) ω
    let b := Window.exponential (∑ j ∈ s, f j) ω
    have ha : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    refine (norm_sub_le_norm_sub_add_norm_sub (a*b) a 1).trans (add_le_add ?_ le_rfl)
    rw [← mul_sub_one,norm_mul,ha,one_mul]
    exact ih

theorem Division.pointwise (d : Division g F G) (n : ℕ) (ω : Field 2) :
    ‖Window.exponential g.val ω -
      Window.exponential (F n).val ω * Window.exponential (G n).val ω‖ ≤
        2 * ∑ k, deviation (d.piece k n).val ω := by
  rw [d.sum n,exponential_add,exponential_add,← mul_sub_one,norm_mul,norm_mul,
    show ‖Window.exponential (F n).val ω‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
    show ‖Window.exponential (G n).val ω‖ = 1 from Complex.norm_exp_ofReal_mul_I _,
    one_mul,one_mul]
  refine (telescope (fun k => (d.piece k n).val) ω _).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    change ‖Window.exponential _ _ - 1‖ = 2 * (‖Window.exponential _ _ - 1‖ / 2)
    ring

theorem paired_integral (j : ι → ℕ) (Q : ι → Pair) (f g : Annulus t) (i : ι) :
    Tilt.paired h j Q f g i =
      ∫ σ, Tilt.signal h f (j i) σ * Tilt.signal h g (j i) σ ∂(fieldMeasure (Q i)).toMeasure := by
  change _ = ∫ σ, _ ∂vacuum.withDensity (fun σ => ENNReal.ofReal ((Q i).source σ))
  rw [integral_withDensity_eq_integral_toReal_smul (Q i).source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [ENNReal.toReal_ofReal ((Q i).source_nonneg σ),Complex.real_smul])

theorem phase_integral (j : ι → ℕ) (Q : ι → Pair) (g : Annulus t) (i : ι) :
    Thermal.Dose.Uniform.phase h j Q g.val i = ∫ σ, Tilt.signal h g (j i) σ ∂(fieldMeasure (Q i)).toMeasure := by
  change _ = ∫ σ, _ ∂vacuum.withDensity (fun σ => ENNReal.ofReal ((Q i).source σ))
  rw [integral_withDensity_eq_integral_toReal_smul (Q i).source_measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun σ => by
    simp only [ENNReal.toReal_ofReal ((Q i).source_nonneg σ),Tilt.signal])

include hS in
theorem Division.estimate (d : Division g F G) (j : ι → ℕ) (Q : ι → Pair) (n : ℕ) (i : ι) :
    ‖Thermal.Dose.Uniform.phase h j Q g.val i - Tilt.paired h j Q (F n) (G n) i‖ ≤
      2 * ∑ k, ∫ σ, sample h (d.piece k n).val (j i) σ ∂(fieldMeasure (Q i)).toMeasure := by
  let μ := (fieldMeasure (Q i)).toMeasure
  have hc (f : Annulus t) := Tilt.continuous_signal h hS f (j i)
  have h₁ : Integrable (Tilt.signal h g (j i)) μ :=
    (hc g).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h₂ : Integrable (fun σ => Tilt.signal h (F n) (j i) σ * Tilt.signal h (G n) (j i) σ) μ :=
    ((hc (F n)).mul (hc (G n))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ha (k : Face) := (valid h hS (d.piece k n).val (j i)).int μ
  rw [phase_integral,paired_integral,← integral_sub h₁ h₂,← integral_finsetSum _ (fun k _ => ha k),
    ← integral_const_mul]
  exact norm_integral_le_of_norm_le ((integrable_finsetSum _ (fun k _ => ha k)).const_mul _)
    (.of_forall fun σ => d.pointwise n (Window.normalized h (j i) σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
