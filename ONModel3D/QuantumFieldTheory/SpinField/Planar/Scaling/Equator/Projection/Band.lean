module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Exterior
public import UniqueCFT.Conformal.Diamond.Geometry
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith

/-!
# Smooth deletion of the light cone

The exceptional set has zero volume by slicing along time. Multiplying
by a smooth cutoff removes a genuine open band while preserving the
support constraint of the original window.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Band

open Critical QFTInfra.Foundation UniqueCFT.Diamond MeasureTheory Filter
open scoped ContDiff Topology

theorem away : ∀ᵐ x : Point 2, minkowski x x ≠ 0 := by
  let e : (Fin 2 → ℝ) × ℝ ≃ᵐ Point 2 :=
    MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have he : MeasurePreserving e :=
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm _).comp
      Measure.measurePreserving_swap
  have h : ∀ᵐ p : (Fin 2 → ℝ) × ℝ, p.2 ^ 2 ≠ (p.1 0) ^ 2 + (p.1 1) ^ 2 := by
    rw [Measure.volume_eq_prod]
    refine (Measure.ae_prod_iff_ae_ae ?_).mpr (Eventually.of_forall fun y => ?_)
    · exact (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet.compl
    · let r := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
      filter_upwards [volume.ae_ne r, volume.ae_ne (-r)] with t ht ht'
      have hr : r ^ 2 = y 0 ^ 2 + y 1 ^ 2 := Real.sq_sqrt (by positivity)
      intro heq
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (heq.trans hr.symm)).elim ht ht'
  rw [← he.map_eq, e.measurableEmbedding.ae_map_iff]
  filter_upwards [h] with p hp
  change p.2 * p.2 - p.1 0 * p.1 0 - p.1 1 * p.1 1 ≠ 0
  intro heq
  apply hp
  linarith

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

def weight (n : ℕ) (x : Point 2) := bump (n * minkowski x x)

theorem smooth (n : ℕ) : ContDiff ℝ ∞ (weight n) := by
  exact bump.contDiff.comp (show ContDiff ℝ ∞ (fun x => n * minkowski x x) by
    unfold minkowski
    fun_prop)

theorem size (n : ℕ) (x : Point 2) : |weight n x| ≤ 1 :=
  (abs_of_nonneg bump.nonneg).trans_le bump.le_one

theorem vanishes {x : Point 2} (hx : minkowski x x ≠ 0) :
    ∀ᶠ n in atTop, weight n x = 0 := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * |minkowski x x|) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.mpr hx)
  filter_upwards [h.eventually (eventually_ge_atTop bump.rOut)] with n hn
  apply bump.zero_of_le_dist
  rwa [dist_zero_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast]

variable {f : RealTest} {D : Set (Point 2)}

def kept (hf : Inside D f) (n : ℕ) : RealTest :=
  (hf.1.mul_left (f := fun x => 1 - weight n x)).toSchwartzMap
    ((contDiff_const.sub (smooth n)).mul f.smooth')

def lost (hf : Inside D f) (n : ℕ) : RealTest :=
  (hf.1.mul_left (f := weight n)).toSchwartzMap ((smooth n).mul f.smooth')

theorem split (hf : Inside D f) (n : ℕ) : f - kept hf n = lost hf n := by
  refine SchwartzMap.ext fun x => ?_
  change f x - (1 - weight n x) * f x = weight n x * f x
  rw [sub_mul, one_mul, sub_sub_cancel]

theorem kept_inside (hf : Inside D f) (n : ℕ) : Inside D (kept hf n) :=
  ⟨hf.1.mul_left (f := fun x => 1 - weight n x),
    (tsupport_mul_subset_right (f := fun x => 1 - weight n x)).trans hf.2⟩

theorem lost_inside (hf : Inside D f) (n : ℕ) : Inside D (lost hf n) :=
  ⟨hf.1.mul_left (f := weight n), (tsupport_mul_subset_right (f := weight n)).trans hf.2⟩

theorem off (hf : Inside D f) (n : ℕ) {x : Point 2} (hx : x ∈ tsupport ⇑(kept hf n)) :
    minkowski x x ≠ 0 := by
  intro h
  have hc : Continuous fun y => (n : ℝ) * minkowski y y := by unfold minkowski; fun_prop
  have ht := hc.tendsto x
  rw [h, mul_zero] at ht
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [ht.eventually bump.eventuallyEq_one] with y hy
  change (1 - bump (n * minkowski y y)) * f y = 0
  rw [show bump (n * minkowski y y) = 1 from hy, sub_self, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Band
end
