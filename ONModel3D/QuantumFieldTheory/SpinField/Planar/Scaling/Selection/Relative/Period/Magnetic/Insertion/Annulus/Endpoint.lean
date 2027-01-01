module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Series
import Mathlib.Tactic.Linarith

/-! Slicing a contact by a hard hole retains exactly the first finitely many half-open bands, up to their null boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak

open MeasureTheory Module Finset Filter
open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (integral_shift_scale)
open Network.Flow.Joint.Density.Annulus (Total total total_spec)
open QFTInfra.Foundation (radius)
open Stress.Geometry (continuous_radius radius_smul)
open scoped Topology Classical


variable {J : Type} [CommRing J] [Algebra ℝ J]
    {f g : ℕ → Vector → J} {x y : J} {s t : Set Vector}

open Filter _root_.Metric
open scoped Topology

theorem ae_radius (x : Vector) (r : ℝ) : ∀ᵐ y : Vector, radius (y-x) ≠ r := by
  have h := measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_sphere volume (WithLp.toLp 2 x) r)
  filter_upwards [(PiLp.volume_preserving_toLp (Fin 3)).quasiMeasurePreserving.ae h] with y hy
  intro he
  apply hy
  rw [mem_sphere,dist_eq_norm,← WithLp.toLp_sub]
  simpa only [QFTInfra.Foundation.radius,EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs] using he

def carve (f : Vector → J) (x : Vector) (R B : ℝ) (n : ℕ) (y : Vector) :=
  if shrinking R B n < radius (y-x) then f y else 0

def region (x : Vector) (R : ℝ) := {y | radius (y-x) < R}

def peel (x : Vector) (R B : ℝ) (n : ℕ) :=
  band x (shrinking R B (n+1)) (shrinking R B n)

theorem region_measurable (x : Vector) (R : ℝ) : MeasurableSet (region x R) :=
  (isOpen_lt (continuous_radius.comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

omit [Algebra ℝ J] in
theorem carve_aux (f : Vector → J) {x : Vector} {R B : ℝ}
    (hR : 0 < R) (hB : 1 < B) {y : Vector} (hy : y ∈ region x R)
    (n : ℕ) :
    ∑ k ∈ range n, (peel x R B k).indicator f y =
      if shrinking R B n ≤ radius (y-x) then f y else 0 := by
  induction n with
  | zero =>
    rw [range_zero,sum_empty,ite_eq_right]
    simpa only [shrinking,pow_zero,inv_one,mul_one] using not_le.mpr hy
  | succ n ih =>
    rw [sum_range_succ,ih]
    simp only [Set.indicator,peel,band,Set.mem_ofPred_eq]
    have h : shrinking R B (n+1) ≤ shrinking R B n :=
      shrinking_anti hR hB (Nat.le_succ _)
    by_cases hr : shrinking R B n ≤ radius (y-x)
    · simp only [hr,h.trans hr,ite_true,hr.not_gt,and_false,ite_false,add_zero]
    rw [ite_eq_right hr,zero_add]
    simp only [not_le.mp hr,and_true]

theorem carve_total {f : Vector → J} {x : Vector} {R B : ℝ}
    (hR : 0 < R) (hB : 1 < B) (v : ℕ → J) (hv : ∀ k, Total (peel x R B k) f (v k)) (n : ℕ) :
    Total (region x R) (carve f x R B n) (∑ k ∈ range n, v k) := by
  have ht := Weak.sum (range n) fun k _ => Weak.indicator (hv k) (band_measurable ..)
  intro μ
  have he : (fun y => μ (∑ k ∈ range n, (peel x R B k).indicator f y)) =ᵐ[volume]
      (region x R).indicator (fun y => μ (carve f x R B n y)) := by
    filter_upwards [ae_radius x (shrinking R B n)] with y hy
    by_cases hr : y ∈ region x R
    · rw [Set.indicator_of_mem hr,carve_aux f hR hB hr,carve]
      simp only [le_iff_lt_or_eq,or_iff_left (Ne.symm hy)]
    rw [Set.indicator_of_notMem hr,sum_eq_zero, map_zero]
    intro k _
    apply Set.indicator_of_notMem
    intro hk
    apply hr
    exact hk.2.trans_le (by
      simpa only [shrinking,pow_zero,inv_one,mul_one] using shrinking_anti hR hB (Nat.zero_le k))
  have h := ht μ
  rw [integrableOn_univ,setIntegral_univ] at h
  exact ⟨(integrable_indicator_iff (region_measurable ..)).mp (h.1.congr he),
    h.2.trans ((integral_congr_ae he).trans (integral_indicator (region_measurable ..)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Weak
end
