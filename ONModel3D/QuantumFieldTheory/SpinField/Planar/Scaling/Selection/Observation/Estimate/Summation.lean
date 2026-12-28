module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Pairing

/-! Exact summation by parts for the centered lattice derivative. Only
the multiplier needs finite support. In particular the stress moment
may be taken on the entire lattice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Displacement renaming step → unitStep

variable {w : Site → ℝ}

theorem summable_weight (hw : (Function.support w).Finite) (f : Site → ℝ) :
    Summable (fun z => w z * f z) := by
  classical
  refine summable_of_ne_finset_zero (s := hw.toFinset) fun z hz => ?_
  rw [show w z = 0 from not_not.mp (mt hw.mem_toFinset.mpr hz), zero_mul]

theorem shift_sum (a : Spacing) (i : Fin 3) (hw : (Function.support w).Finite) (f : Site → ℝ) :
    HasSum (fun z => diff a i w z * f z) (-(∑' z, w z * diff a i f z)) := by
  have hp := summable_weight hw (fun z => f (z + unitStep i))
  have hm := summable_weight hw (fun z => f (z - unitStep i))
  have hs := (((Equiv.addRight (unitStep i)).hasSum_iff.mpr hm.hasSum).sub
    ((Equiv.subRight (unitStep i)).hasSum_iff.mpr hp.hasSum)).mul_left (a.val⁻¹ / 2)
  have hd : (∑' z, w z * diff a i f z) =
      (a.val⁻¹ / 2) * ((∑' z, w z * f (z + unitStep i)) - (∑' z, w z * f (z - unitStep i))) := by
    rw [← hp.tsum_sub hm, ← tsum_mul_left]
    exact tsum_congr fun z => by simp only [diff]; ring
  rw [hd, ← mul_neg, neg_sub]
  apply hs.congr_fun
  intro z
  change _ = (a.val⁻¹ / 2) * (w (z + unitStep i) * f (z + unitStep i - unitStep i) -
    w (z - unitStep i) * f (z - unitStep i + unitStep i))
  rw [diff, add_sub_cancel_right, sub_add_cancel]
  ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r : ℕ} {B : ℝ}
    (l : Fin n → Fin 2) (x : Fin n → Site) (a : Spacing) (U : Raw)

/-- The signs of the physical divergence and the gradient pairing are
opposite. Both sums include sites immediately outside the support. -/
theorem by_parts (hν : IsFreeBoundaryState betaChi ν) (hU : Construction.Mesh.Local ν U r B)
    (W : Fin 3 → Site → ℝ) (hw : ∀ j, (Function.support (W j)).Finite) :
    HasSum (fun z => ∑ j, ∑ i, diff a i (W j) z * moment ν l x (tensor a U i j) z)
      (-(∑' z, ∑ j, W j z * moment ν l x (vector a U j) z)) := by
  have hg := hasSum_sum (s := Finset.univ) fun j _ =>
    hasSum_sum (s := Finset.univ) fun i _ =>
      shift_sum a i (hw j) (moment ν l x (tensor a U i j))
  have hv := hasSum_sum (s := Finset.univ) fun j _ =>
    hasSum_sum (s := Finset.univ) fun i _ =>
      (summable_weight (hw j) (diff a i (moment ν l x (tensor a U i j)))).hasSum
  simp only [moment_vector l x hν hU, Finset.mul_sum, hv.tsum_eq]
  simpa only [Finset.sum_neg_distrib] using hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
