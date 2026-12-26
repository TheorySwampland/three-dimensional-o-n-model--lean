module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sum
import NonzeroQFT.SelectionSupport

/-! Expand a translated magnetic power over the original finite sample.
Only the spin sites move. Every vertex keeps its positive cell weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Translation

open Critical MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint IsUnitBumpAt shiftProbe shiftProbe_apply exists_box_of_hasCompactSupport)

variable {S : LatticeFamily} {k : ℕ} {s : Finset Site} {a : Spacing}
  {f : RealTest} {x : Point 2} {δ : ℝ}

def Sample (a : Spacing) (f : RealTest) (s : Finset Site) : Prop :=
  ∀ i ∉ s, f (latticePoint a.val i) = 0

theorem sample_exists (a : Spacing) (hf : IsUnitBumpAt f x δ) :
    ∃ s : Finset Site, Sample a f s ∧ ∀ i : ↥s, dist (latticePoint a.val i.val) x ≤ δ := by
  classical
  obtain ⟨r, hr⟩ := exists_box_of_hasCompactSupport a.property hf.hasCompactSupport
  refine ⟨(box r).filter fun i => f (latticePoint a.val i) ≠ 0, fun i hi => ?_,
    fun i => Metric.mem_closedBall.mp (hf.support (Finset.mem_filter.mp i.property).2)⟩
  exact by_contra fun h => hi (Finset.mem_filter.mpr ⟨by_contra fun hn => h (hr i hn), h⟩)

def weight (a : Spacing) (f : RealTest) (u : Fin k → ↥s) : ℝ :=
  ∏ i, a.val ^ 3 * f (latticePoint a.val (u i).val)

theorem weight_nonneg (a : Spacing) (hf : IsUnitBumpAt f x δ) (u : Fin k → ↥s) :
    0 ≤ weight a f u :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (pow_nonneg a.property.le _) (hf.nonneg _)

theorem weight_sum (hs : Sample a f s) (k : ℕ) :
    ∑ u : Fin k → ↥s, weight a f u = gridMass a f ^ k := by
  have h : gridMass a f = ∑ i : ↥s, a.val ^ 3 * f (latticePoint a.val i.val) := by
    rw [Finset.sum_coe_sort s (fun i => a.val ^ 3 * f (latticePoint a.val i))]
    exact (gridMass_hasSum a f).unique (hasSum_sum_of_ne_finset_zero fun i hi => by
      rw [hs i hi, mul_zero])
  rw [h, ← Fin.prod_const]
  exact (Fintype.prod_sum (fun (_ : Fin k) (i : ↥s) =>
    a.val ^ 3 * f (latticePoint a.val i.val))).symm

/-- A fixed configuration of k sites, including all normalization factors
for the field. The cell volumes belong to the weights. -/
def row (t : ℝ) (u : Fin k → Site) (σ : SpinConfiguration 2) : ℂ :=
  ((t ^ k : ℝ) : ℂ) * ∏ i, (XY.point (σ (u i)) : ℂ)

theorem row_continuous (t : ℝ) (u : Fin k → Site) : Continuous (row t u) := by
  apply continuous_const.mul
  exact continuous_finsetProd _ fun i _ => continuous_subtypeVal.comp
    (XY.point.continuous.comp (continuous_apply (u i)))

theorem shift_sample (a : Spacing) (w i : Site) (f : RealTest) :
    shiftProbe (latticePoint a.val w) f (latticePoint a.val (w + i)) =
      f (latticePoint a.val i) := by
  rw [shiftProbe_apply]
  congr 1
  funext j
  simp [latticePoint, mul_add]

private theorem magnetic_sum (hS : IsRawField S) (z : UnitFn) (hs : Sample a f s)
    (w : Site) (σ : SpinConfiguration 2) :
    magnetic ((z a).val • S a σ) (shiftProbe (latticePoint a.val w) f) =
      ∑ i : ↥s, ((a.val ^ 3 * f (latticePoint a.val i.val) : ℝ) : ℂ) *
        (((z a).val : ℂ) * (XY.point (σ (w + i.val)) : ℂ)) := by
  have he := (Equiv.addLeft w).hasSum_iff.mpr (hasSum_magnetic hS z a σ
    (shiftProbe (latticePoint a.val w) f))
  let T (i : Site) := ((a.val ^ 3 * f (latticePoint a.val i) : ℝ) : ℂ) *
    (((z a).val : ℂ) * (XY.point (σ (w + i)) : ℂ))
  refine Eq.trans ?_ (Finset.sum_coe_sort s T).symm
  have h : HasSum T (magnetic ((z a).val • S a σ) (shiftProbe (latticePoint a.val w) f)) := by
    apply he.congr_fun
    intro i
    change T i = ((a.val ^ 3 * (z a).val * shiftProbe (latticePoint a.val w) f
      (latticePoint a.val (w + i)) : ℝ) : ℂ) * (XY.point (σ (w + i)) : ℂ)
    rw [shift_sample]
    simp only [T, Complex.ofReal_mul]
    ring
  exact h.unique (hasSum_sum_of_ne_finset_zero fun i hi => by
    simp only [T, hs i hi, mul_zero, Complex.ofReal_zero, zero_mul])

theorem magnetic_power (hS : IsRawField S) (z : UnitFn) (hs : Sample a f s)
    (w : Site) (σ : SpinConfiguration 2) (k : ℕ) :
    magnetic ((z a).val • S a σ) (shiftProbe (latticePoint a.val w) f) ^ k =
      ∑ u : Fin k → ↥s, (weight a f u : ℂ) * row (z a).val (fun i => w + (u i).val) σ := by
  rw [magnetic_sum hS z hs, ← Fin.prod_const, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun u _ => by
    simp only [weight, row, Complex.ofReal_prod, Complex.ofReal_pow]
    simp only [Finset.prod_mul_distrib, Fin.prod_const]

theorem magnetic_power_base (hS : IsRawField S) (z : UnitFn) (hs : Sample a f s)
    (σ : SpinConfiguration 2) (k : ℕ) :
    magnetic ((z a).val • S a σ) f ^ k =
      ∑ u : Fin k → ↥s, (weight a f u : ℂ) * row (z a).val (fun i => (u i).val) σ := by
  have he : shiftProbe (latticePoint a.val 0) f = f := by
    ext y
    rw [shiftProbe_apply, show latticePoint a.val 0 = 0 by ext i; simp [latticePoint], sub_zero]
  simpa only [he, zero_add] using magnetic_power hS z hs 0 σ k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Translation
end
