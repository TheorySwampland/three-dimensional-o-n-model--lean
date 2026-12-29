module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Leakage.Arc.Integral

/-! The seam price as a function of radius and the fixed abscissa. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open Filter Set Real MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Polygon
open Leakage (labels seam extent_bounds)

variable {S : Finset Sweep.Site → ℝ} {M w N r X x : ℝ} {n : ℕ}

def raw (S : Finset Sweep.Site → ℝ) (n : ℕ) (r X : ℝ) :=
  seamCost S r (extent n r X) (rounded n (extent n r X) r) (cut n)

def mean (S : Finset Sweep.Site → ℝ) (n : ℕ) (w r : ℝ) :=
  ∫ x in labels, raw S n r (abscissa n w r x)

theorem mean_exp (S : Finset Sweep.Site → ℝ) (n : ℕ) (w t : ℝ) :
    mean S n w (exp t) = ∫ x in labels, seam S n w t x := by
  unfold mean raw seam Leakage.body Leakage.extent
  simp only [extent_abscissa]

theorem raw_nonneg (hs : StripEntropy S M) (hn : 256 ≤ n) (hl : 0 ≤ extent n r X) :
    0 ≤ raw S n r X :=
  integral_nonneg (seamDensity_nonneg hs (open_rounded _ _ _)
    (tube_subset_rounded (by omega) hl _))

theorem mean_nonneg (hs : StripEntropy S M) (hn : 256 ≤ n)
    (hw : 0 < w) (hnw : 1000 ≤ (n:ℝ)*w) (hr : 0 < r) : 0 ≤ mean S n w r := by
  refine setIntegral_nonneg measurableSet_Icc fun x hx => raw_nonneg hs hn ?_
  rw [extent_abscissa]
  exact le_trans (by positivity) (side_range hn hw hnw hr hx).1

theorem measurable_raw (S : Finset Sweep.Site → ℝ) (hn : 256 ≤ n) :
    Measurable (fun z : ℝ × ℝ => raw S n z.1 z.2) :=
  measurable_seamCost _ (by omega : 0 < n)
    (show Continuous (fun p : ℝ × ℝ => extent n p.1 p.2) by unfold extent; fun_prop)
    continuous_fst _

def area (M : ℝ) (n : ℕ) := 2*M*volume.real (Ioo (0:ℝ) (cut n))

theorem raw_bound (hs : StripEntropy S M) (n : ℕ) (r X : ℝ) :
    ‖raw S n r X‖ ≤ area M n * r^2 := by
  rw [area,show 2*M*volume.real (Ioo (0:ℝ) (cut n))*r^2 =
    (r^2*(2*M))*volume.real (Ioo (0:ℝ) (cut n)) by ring]
  refine norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun θ _ => ?_
  rw [Real.norm_eq_abs,seamDensity,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [two_mul]
  exact (abs_sub ..).trans (add_le_add (rootCost_bound hs.site _ _) (rootCost_bound hs.site _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
