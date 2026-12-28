module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-! A fixed family of real magnetic test functions in the physical
annulus is read in the probe unit of the selected cluster. The ratio
of this unit to the endpoint unit is bounded along that realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation

open MeasureTheory Filter Critical QFTInfra.Foundation
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open Equator.Rigid (factor line tendsto_axial)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology InnerProductSpace

variable {ι I : Type*} {l : Filter ι} {u : ℕ → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {t : ℝ}

/-- Each coordinate may select either real colour. -/
structure Window (t : ℝ) (I : Type*) where
  colour : I → Fin 2
  test : I → RealTest
  inside : ∀ j x, test j x ≠ 0 → t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t

namespace Window

variable (W : Window t I)

def observe (ω : Field 2) (j : I) := ω (componentTest (W.colour j) (W.test j))

theorem continuous : Continuous W.observe :=
  continuous_pi fun _ => continuous_eval_const _

variable {W}

def mesh (h : Realizes ν S p u Q) (i : ℕ) := reciprocal (u i) (h.pos i)

def normalized (h : Realizes ν S p u Q) (i : ℕ) (σ : SpinConfiguration 2) :=
  (probeUnit ν S p (mesh h i)).val • S (mesh h i) σ

def coefficient (h : Realizes ν S p u Q) (t : ℝ) (i : ℕ) :=
  unit t (u i) * ((mesh h i).val ^ 3 * (probeUnit ν S p (mesh h i)).val)

theorem coefficient_limit (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) :
    Tendsto (coefficient h t) atTop (𝓝 (t ^ 3 * Real.sqrt (2 * line Q t))) := by
  have hr := (tendsto_nat_floor_mul_div_atTop ht.le).comp
    (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop)
  have ha := tendsto_axial (m := fun i => ⌊t * (u i : ℝ)⌋₊)
    hν hS hp h.pos h.strict.tendsto_atTop h.limit.1 ht hr
  refine (ha.sqrt.const_mul (t ^ 3)).congr fun i => ?_
  let z := (probeUnit ν S p (mesh h i)).val
  have hz : 0 < z := (probeUnit ν S p (mesh h i)).property
  change t ^ 3 * Real.sqrt (z ^ 2 * NonGaussian.Threshold.axial ν ⌊t * (u i : ℝ)⌋₊) = _
  have hN : 0 < (u i : ℝ) := Nat.cast_pos.mpr (h.pos i)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hz.le, coefficient, unit,
    ← StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi]
  change _ = (t * u i)^3 * Real.sqrt (NonGaussian.Threshold.axial ν ⌊t * (u i : ℝ)⌋₊) *
    (((u i : ℝ)⁻¹)^3 * z)
  field_simp

variable (W)

def table (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) (j : ι → ℕ) : Table ι I where
  colour := W.colour
  window i a x := coefficient h t (j i) * W.test a (latticePoint (mesh h (j i)).val x)
  bounded a := by
    obtain ⟨C,hC⟩ := (coefficient_limit h hν hS hp ht).abs.bddAbove_range
    refine ⟨C * (SchwartzMap.seminorm ℝ 0 0) (W.test a),fun i x => ?_⟩
    rw [abs_mul]
    have hb : |coefficient h t (j i)| ≤ C := hC (Set.mem_range_self (j i))
    exact mul_le_mul hb (SchwartzMap.norm_le_seminorm ℝ (W.test a) _)
      (abs_nonneg _) ((abs_nonneg _).trans hb)

theorem inside_sites (h : Realizes ν S p u Q) (j : ℕ) (a : I) (x : Site)
    (hx : W.test a (latticePoint (mesh h j).val x) ≠ 0) : x ∈ sites t (u j) := by
  have hh := W.inside a _ hx
  rw [norm_sample_site] at hh
  have hN : 0 < (u j : ℝ) := Nat.cast_pos.mpr (h.pos j)
  rw [mem_sites]
  change t / 2 ≤ (u j : ℝ)⁻¹ * ‖x‖ ∧ (u j : ℝ)⁻¹ * ‖x‖ ≤ 2 * t at hh
  rw [← div_eq_inv_mul, le_div_iff₀ hN, div_le_iff₀ hN] at hh
  exact ⟨by linarith [hh.1],hh.2⟩

/-- At every lattice spacing the table is exactly the selected field
smeared in the prescribed annulus. -/
theorem table_read (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) (j : ι → ℕ) (i : ι)
    (σ : SpinConfiguration 2) :
    (W.table h hν hS hp ht j).read t (u (j i)) i σ =
      W.observe (normalized h (j i) σ) := by
  funext a
  let r := mesh h (j i)
  let z := (probeUnit ν S p r).val
  let F := fun x : Site =>
    r.val ^ 3 * z * (W.test a (latticePoint r.val x) * (σ x).val (W.colour a))
  have hs : HasSum F (W.observe (normalized h (j i) σ) a) := by
    refine ((lattice_scaled hS (probeUnit ν S p) r).2 σ
      (componentTest (W.colour a) (W.test a))).congr_fun fun x => ?_
    exact congrArg (r.val ^ 3 * z * ·) (inner_componentTest (N := 2)
      (W.colour a) (W.test a) (latticePoint r.val x) (σ x).val).symm
  have hfin : ∀ x ∉ sites t (u (j i)), F x = 0 := by
    intro x hx
    have he : W.test a (latticePoint r.val x) = 0 := by
      by_contra hn
      exact hx (W.inside_sites h (j i) a x hn)
    simp [F,he]
  have hu := unit_pos ht (h.pos (j i))
  rw [hs.unique (hasSum_sum_of_ne_finset_zero hfin), ← Finset.sum_attach,
    Finset.attach_eq_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (coefficient h t (j i) * W.test a (latticePoint r.val x)) *
    (σ x).val (W.colour a) / unit t (u (j i)) = F x
  rw [div_eq_iff hu.ne']
  dsimp only [F,coefficient,r,z]
  ring

end Window
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation
