module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Support.Footprint

/-! # Finite sums for one moving magnetic window -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Velocity

open Critical NonGaussian MeasureTheory Stress Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open OrderedPhase.Wick (axisDerivative)
open Discrete.Common.Stokes (windowBox kernel grid kernel_zero signal_eq)
open Response (mesh mesh_val)
open Construction.Displacement renaming step → axisStep

open StatisticalMechanics.Stiffness.Joint (tsupport_axisDerivative_subset)

variable {n m : ℕ} {h : ℝ}

theorem window_wide : windowBox n h ⊆ wide n h := fun v hv => by
  refine mem_box_norm.mpr ((mem_box_norm.mp hv).trans ?_)
  push_cast
  linarith

/-- The derivative weight vanishes outside the original window. -/
theorem moving_zero (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) (j : Fin 3)
    {v : Site} (hv : v ∉ windowBox n h) : moving n h j v = 0 := by
  have hc : (0:ℝ) < n := by exact_mod_cast hn
  have hb : (mesh n).val ≤ h := by
    rw [mesh_val hn]
    exact (inv_le_iff_one_le_mul₀' hc).mpr hℓ
  have hz : axisDerivative j (Response.Probe.profile (mesh n) h)
      (Stress.position (mesh n) v) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun ht => hv ?_
    have hp := Response.Support.profile_support hh hb (tsupport_axisDerivative_subset j _ ht)
    rw [Metric.mem_closedBall,dist_zero_right,
      show ‖Stress.position (mesh n) v‖ = (mesh n).val * ‖v‖ from norm_sample_site (mesh n) v,
      mesh_val hn,inv_mul_le_iff₀ hc] at hp
    exact mem_box_norm.mpr ((by linarith : ‖v‖ ≤ 8*((n:ℝ)*h)).trans (Nat.le_ceil _))
  rw [moving,hz,mul_zero,neg_zero]

/-- A translation derivative of one window is a finite sum over lattice sites. -/
theorem moving_eq (z : Spacing → Spacing) (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    (x : Site) (j : Fin 3) (l : Fin 2) (σ : SpinConfiguration 2) :
    External.moving z (mesh n) h (Detector.point (mesh n) x) (0,j) l σ =
      ∑ v ∈ wide n h, (moving n h j v * (z (mesh n)).val) * (σ (x+v)).val l := by
  have he (v : Site) : Stress.position (mesh n) (x+v) - Detector.point (mesh n) x =
      Stress.position (mesh n) v := by
    funext i
    simp only [Stress.position,Detector.point,Pi.sub_apply,Pi.add_apply,Int.cast_add]
    ring
  change -Response.Probe.sample z (mesh n) (axisDerivative j (Response.Probe.profile (mesh n) h))
    (Detector.point (mesh n) x) (External.color l σ) = _
  unfold Response.Probe.sample
  rw [← (Equiv.addLeft x).tsum_eq,← tsum_neg]
  have hm (v : Site) :
      -((mesh n).val ^ 3 * (axisDerivative j (Response.Probe.profile (mesh n) h)
        (Stress.position (mesh n) (x+v) - Detector.point (mesh n) x) *
        ((z (mesh n)).val * (External.color l σ (x+v)).val 0))) =
      (moving n h j v * (z (mesh n)).val) * (σ (x+v)).val l := by
    rw [he,External.color_zero,moving]
    ring
  refine (tsum_congr hm).trans (tsum_eq_sum fun v hv => ?_)
  rw [moving_zero hn hh hℓ j (fun hw => hv (window_wide hw)),zero_mul,zero_mul]

theorem signal_wide (z : Spacing → Spacing) (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    (x : Site) (l : Fin 2) (σ : SpinConfiguration 2) :
    External.signal z (mesh n) h (Detector.point (mesh n) x) l σ =
      ∑ v ∈ wide n h, (kernel n h v * (z (mesh n)).val) * (σ (x+v)).val l := by
  rw [signal_eq z hn hh hℓ]
  refine Finset.sum_subset window_wide fun v _ hv => ?_
  rw [kernel_zero hn hh hℓ hv,zero_mul,zero_mul]

/-- One marked factor in the product of the remaining averaging weights. -/
def slot (f : Site → ℝ) (n : ℕ) (h : ℝ) (i : Fin m) (v : Fin m → Site) : ℝ :=
  f (v i) * ∏ k ∈ Finset.univ.erase i, kernel n h (v k)

def region (m n : ℕ) (h : ℝ) :=
  Fintype.piFinset (fun _ : Fin m => wide n h)

theorem slot_prod (f : Site → ℝ) (i : Fin m) (v : Fin m → Site) :
    slot f n h i v = ∏ k, Function.update (fun _ : Fin m => kernel n h) i f k (v k) := by
  rw [slot,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

/-- Absolute mass of a marked product on the enlarged region. -/
theorem slot_mass (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h) (f : Site → ℝ) (i : Fin m) :
    ∑ v ∈ region m n h, |slot f n h i v| =
      (∑ w ∈ wide n h, |f w|) * (∑ w ∈ windowBox n h, |kernel n h w|)^(m-1) := by
  simp only [slot_prod,Finset.abs_prod]
  rw [region,← Finset.prod_univ_sum (fun _ : Fin m => wide n h)
    (fun k w => |Function.update (fun _ : Fin m => kernel n h) i f k w|),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),Function.update_self]
  congr 1
  have hs : ∑ w ∈ wide n h, |kernel n h w| = ∑ w ∈ windowBox n h, |kernel n h w| :=
    (Finset.sum_subset window_wide fun v _ hv => by
      rw [kernel_zero hn hh hℓ hv,abs_zero]).symm
  rw [Finset.prod_congr rfl (g := fun _ => ∑ w ∈ windowBox n h, |kernel n h w|) fun k hk => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk),hs]]
  rw [Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,
    Fintype.card_fin]

/-- Resolve one moving window and all remaining windows at the same time. -/
theorem slot_eq (z : Spacing → Spacing) (hn : 0 < n) (hh : 0 < h) (hℓ : 1 ≤ (n:ℝ)*h)
    (l : Fin m → Fin 2) (x : Fin m → Site) (i : Fin m) (j : Fin 3)
    (σ : SpinConfiguration 2) :
    External.moving z (mesh n) h (Detector.point (mesh n) (x i)) (0,j) (l i) σ *
      ∏ k ∈ Finset.univ.erase i,
        External.signal z (mesh n) h (Detector.point (mesh n) (x k)) (l k) σ =
      ∑ v ∈ region m n h, ((z (mesh n)).val^m * slot (moving n h j) n h i v) *
        ∏ k, (σ ((x+v) k)).val (l k) := by
  let F (k : Fin m) (w : Site) :=
    (Function.update (fun _ : Fin m => kernel n h) i (moving n h j) k w * (z (mesh n)).val) *
      (σ (x k + w)).val (l k)
  have hl : External.moving z (mesh n) h (Detector.point (mesh n) (x i)) (0,j) (l i) σ *
      ∏ k ∈ Finset.univ.erase i,
        External.signal z (mesh n) h (Detector.point (mesh n) (x k)) (l k) σ =
      ∏ k, ∑ w ∈ wide n h, F k w := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),moving_eq z hn hh hℓ]
    congr 1
    · simp only [F,Function.update_self]
    · refine Finset.prod_congr rfl fun k hk => ?_
      rw [signal_wide z hn hh hℓ]
      simp only [F,Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hl,Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [F,Finset.prod_mul_distrib,Fin.prod_const,slot_prod,Pi.add_apply]
  ring

/-- Integrate the variation of one marked window against the raw spin moments. -/
theorem variation_eq {ν : Mesh.Grid.Law} (z : Spacing → Spacing) (hn : 0 < n) (hh : 0 < h)
    (hℓ : 1 ≤ (n:ℝ)*h) (l : Fin m → Fin 2) (x : Fin m → Site) (i : Fin m) :
    (∫ σ, External.variation z (mesh n) h (Detector.point (mesh n) ∘ x) l
      (Detector.point (mesh n) ∘ x) i σ ∂ν.toMeasure) =
      ∑ j, Detector.point (mesh n) (x i) j * ∑ v ∈ region m n h,
        ((z (mesh n)).val^m * slot (moving n h j) n h i v) * spinMoment ν l (x+v) := by
  have he (σ : SpinConfiguration 2) :
      External.variation z (mesh n) h (Detector.point (mesh n) ∘ x) l
        (Detector.point (mesh n) ∘ x) i σ =
      ∑ j, Detector.point (mesh n) (x i) j * ∑ v ∈ region m n h,
        ((z (mesh n)).val^m * slot (moving n h j) n h i v) *
          ∏ k, (σ ((x+v) k)).val (l k) := by
    simp only [External.variation,Function.comp_apply,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc,slot_eq z hn hh hℓ]
  have hi (v : Fin m → Site) : Integrable
      (fun σ : SpinConfiguration 2 => ∏ k, (σ ((x+v) k)).val (l k)) ν.toMeasure :=
    (continuous_spinProduct (N := 2) l (x+v)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [he]
  rw [integral_finsetSum _ fun j _ =>
    (integrable_finsetSum _ fun v _ => (hi v).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,integral_finsetSum _ fun v _ => (hi v).const_mul _]
  simp only [integral_const_mul,spinMoment]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Velocity
end
