module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.Linarith

/-!
# Enlarging the measured support of the Gaussian grid

The free first moment in the local estimate is uniform over enclosing
cubes, so a larger support constant does not affect the moment cost.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology
open NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem Local.enlarge {F : SpinConfiguration 2 → Tensor} {r s : ℕ} {B : ℝ}
    (h : Local ν F r B) (hrs : r ≤ s) : Local ν F s B where
  cubic := h.cubic
  traceless := h.traceless
  measurable := h.measurable
  support := fun i j => (h.support i j).mono (Finset.coe_subset.mpr (Cut.box_subset hrs))
  invariant := h.invariant
  free := fun n hn => h.free n (hrs.trans hn)
  state := h.state

theorem LocalBound.mono_radius {U : Network} {h : ℕ → ℝ} {A C K q R a δ : ℝ}
    (hl : LocalBound ν U h A C K q) (hh : ReportScaleBound h a δ) (hR : C ≤ R) :
    LocalBound ν U h A R K q := by
  filter_upwards [hl, hh.positive, hh.tendsto_log.eventually_ge_atTop 0] with n hn hp hlog
  change 0 ≤ Real.log (1 / h n) at hlog
  exact hn.enlarge (Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hR (by positivity)) (by positivity)))

theorem Grid.gaussian_localBound_of_le {k : ℕ}
    (hν : IsFreeBoundaryState betaChi ν) (hk : 4 ≤ (k : ℝ)) (D : ℝ)
    {α κ A R : ℝ} (hs : Parameters α κ) (hA : 0 ≤ A) (hR : 102 ≤ R) :
    LocalBound ν (Grid.gaussian ν k hk D) (reportScale α κ) A R
      (Grid.Net.bound (Grid.Window.standard k hk) k) 24 := by
  have hδ : (1 / 200 : ℝ) * (α / 20) * κ < 1 := by
    linarith only [hs.alpha_le, mul_le_mul_of_nonneg_left hs.kappa_lt.le hs.alpha.le]
  exact (Grid.gaussian_localBound hν hk D hs.alpha hs.kappa hδ hA).mono_radius
    (reportScale_bound hs.alpha hs.kappa) hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
