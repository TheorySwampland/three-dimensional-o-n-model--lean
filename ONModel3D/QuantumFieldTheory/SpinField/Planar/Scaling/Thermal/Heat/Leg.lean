module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Dipole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sampling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann.Window
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! The lattice dipole in unit window coordinates. At mesh `a` and
radius `r`, the same spin is read by rounding in the window at mesh
`a/r`. The density normalization of the test gives the new cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open Infrared (Dipole sample resize)
open StatisticalMechanics.PhaseDiagram.XY (point)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint translationSite)
open scoped ComplexConjugate

abbrev Position := Point 2 × Point 2
abbrev Pair := Site × Site

def mesh (a r : Spacing) : Spacing := ⟨a.val / r.val, div_pos a.property r.property⟩

def index (a : Spacing) (u : Position) : Pair :=
  (Collision.cell a u.1, Collision.cell a u.2)

def test (a : Spacing) (H : Dipole) (u : Position) : ℝ :=
  H.1 (rounded a u.1) * H.2 (rounded a u.2)

def leg (a : Spacing) (σ : SpinConfiguration 2) (f : RealTest) (x : Point 2) : ℂ :=
  (f (rounded a x) : ℂ) * (point (σ (Collision.cell a x)) : ℂ)

def realPair (p : Pair) (σ : SpinConfiguration 2) : ℝ :=
  ((point (σ p.1) : ℂ) * conj (point (σ p.2) : ℂ)).re

theorem realPair_le (p : Pair) (σ : SpinConfiguration 2) : |realPair p σ| ≤ 1 := by
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj,
    Circle.norm_coe, Circle.norm_coe, one_mul])

theorem continuous_realPair (p : Pair) : Continuous (realPair p) := by
  have hc (i : Site) : Continuous fun σ : SpinConfiguration 2 => (point (σ i) : ℂ) :=
    continuous_subtypeVal.comp (point.continuous.comp (continuous_apply i))
  exact Complex.continuous_re.comp ((hc p.1).mul (Complex.continuous_conj.comp (hc p.2)))

variable {a : Spacing} {S : LatticeFamily}

theorem measurable_index (a : Spacing) : Measurable (index a) :=
  ((measurable_cell a).comp measurable_fst).prodMk ((measurable_cell a).comp measurable_snd)

theorem integrable_test (ha : a.val ≤ 1) (H : Dipole) : Integrable (test a H) :=
  (integrable_rounded H.1 ha).mul_prod (integrable_rounded H.2 ha)

theorem integrable_leg (ha : a.val ≤ 1) (σ : SpinConfiguration 2) (f : RealTest) :
    Integrable (leg a σ f) := by
  have ht := (measurable_of_countable (fun i : Site => (point (σ i) : ℂ))).comp
    (measurable_cell a)
  have hf := Complex.continuous_ofReal.measurable.comp
    (f.continuous.measurable.comp (measurable_rounded a))
  refine (integrable_rounded f ha).abs.mono' (hf.mul ht).aestronglyMeasurable ?_
  filter_upwards with x
  simp [leg]

private theorem grid (ha : a.val ≤ 1) (σ : SpinConfiguration 2) (f : RealTest) :
    (∫ x, leg a σ f x) = ∑' i : Site, a.val^3 •
      ((f (latticePoint a.val i) : ℂ) * (point (σ i) : ℂ)) := by
  have h (i : Site) : translationSite a.val (latticePoint a.val i) = i := by
    funext j
    simp [translationSite, latticePoint, mul_div_cancel_left₀ _ a.property.ne']
  simpa only [h] using! Critical.integral_grid
    (F := fun y => (f y : ℂ) * (point (σ (translationSite a.val y)) : ℂ))
      a (by simpa only [h] using! integrable_leg ha σ f)

theorem magnetic_eq (hS : IsRawField S) (z : UnitFn) (r : Spacing)
    (ha : (mesh a r).val ≤ 1) (σ : SpinConfiguration 2) (f : RealTest) :
    magnetic ((z a).val • S a σ) (resize f r.val) =
      ((z a).val : ℂ) * ∫ x, leg (mesh a r) σ f x := by
  rw [grid ha, ← tsum_mul_left]
  symm
  apply HasSum.tsum_eq
  refine (hasSum_magnetic hS z a σ (resize f r.val)).congr_fun fun i => ?_
  have hp : latticePoint (mesh a r).val i = r.val⁻¹ • latticePoint a.val i := by
    funext j
    simp only [mesh, latticePoint, Pi.smul_apply, smul_eq_mul]
    ring
  rw [Infrared.resize_apply f r.property, hp]
  simp only [mesh, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_inv]
  ring

/-- The unit remains that of the original mesh, even though the cells
in the integration variable have been rescaled. -/
theorem sample_eq (hS : IsRawField S) (z : UnitFn) (r : Spacing)
    (ha : (mesh a r).val ≤ 1) (H : Dipole) (σ : SpinConfiguration 2) :
    sample hS z a (H.scale r.val) σ = (z a).val ^ 2 *
      ∫ u, test (mesh a r) H u * realPair (index (mesh a r) u) σ := by
  have hj : Integrable (fun x => conj (leg (mesh a r) σ H.2 x)) := by
    have h := integrable_leg ha σ H.2
    refine h.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable h.1) ?_
    filter_upwards with x
    rw [Complex.norm_conj]
  have hi := (integrable_leg ha σ H.1).mul_prod hj
  change (magnetic ((z a).val • S a σ) (resize H.1 r.val) *
    conj (magnetic ((z a).val • S a σ) (resize H.2 r.val))).re = _
  rw [magnetic_eq hS z r ha, magnetic_eq hS z r ha, map_mul,
    Complex.conj_ofReal, mul_mul_mul_comm, ← sq, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, ← integral_conj, ← integral_prod_mul]
  refine congrArg ((z a).val ^ 2 * ·) ((integral_re hi).symm.trans ?_)
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  change (((H.1 (rounded (mesh a r) u.1) : ℂ) * (point (σ (Collision.cell (mesh a r) u.1)) : ℂ)) *
    conj ((H.2 (rounded (mesh a r) u.2) : ℂ) * (point (σ (Collision.cell (mesh a r) u.2)) : ℂ))).re = _
  simp only [test, index, realPair, map_mul, Complex.conj_ofReal,
    mul_mul_mul_comm (H.1 _ : ℂ) _ (H.2 _ : ℂ), ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
