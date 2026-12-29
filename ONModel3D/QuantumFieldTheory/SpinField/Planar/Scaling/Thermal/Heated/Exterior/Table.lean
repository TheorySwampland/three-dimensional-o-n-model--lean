module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Tilt
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Reweight

/-! Compact changes of the critical law dominate the homogeneous
heated field in each neutral charge. Together with the exterior
vertex estimate this bounds the entire error from truncation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter
open Dipole (corr)
open Dose (arm table)
open Reheat (row)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {T : ℕ → ℝ} {k M R : ℕ} {r A D β t d : ℝ} {x y : Fin k → Site} {Λ : Finset Site}

theorem tilt_limit (hd : 0 ≤ d) (hβ : 0 ≤ β-d) (S : Finset LatticeBond) (p : XY.Charge ↥Λ) :
    readings (XY.freeState (β-d)) (observe (XY.chargeTest p 1)) ≤
      readings (XY.freeState β) (observe (XY.chargeTest p 1) * bondTilt 2 S (fun _ => d)) /
        readings (XY.freeState β) (bondTilt 2 S (fun _ => d)) := by
  let F := observe (XY.chargeTest p 1)
  let B := bondTilt 2 S (fun _ => d)
  have ha := XY.tendsto_freeLaw (show 0 ≤ β by linarith only [hβ,hd]) eventually_subset_box
  have hb := XY.tendsto_freeLaw hβ eventually_subset_box
  have hB : 0 < readings (XY.freeState β) B :=
    OrderedPhase.Longitudinal.integral_weight_pos _ B.continuous (fun _ => Real.exp_pos _)
  refine le_of_tendsto_of_tendsto
    (((continuous_readings_test F).tendsto _).comp hb)
    ((((continuous_readings_test (F*B)).tendsto _).comp ha).div
      (((continuous_readings_test B).tendsto _).comp ha) hB.ne') ?_
  filter_upwards [eventually_subset_box Λ,eventually_subset_box (S.image Prod.fst),
    eventually_subset_box (S.image target)] with n hn hx hy
  exact tilt_lower hβ hd hn (S := S) (fun _ he =>
    ⟨hx (Finset.mem_image_of_mem _ he),hy (Finset.mem_image_of_mem _ he)⟩) p

theorem table_lower (hν : IsFreeBoundaryState betaChi ν)
    (hβ : temperature betaChi T R t ∈ Set.Icc 0 betaChi)
    (hx : ∀ i, x i ∈ box (M*R)) (hy : ∀ i, y i ∈ box (M*R)) :
    corr (row T t R) (signal x y) ≤ corr (table ν T M R t) (signal x y) := by
  let Λ := box (M*R)
  let a := fun i => (⟨x i,hx i⟩ : ↥Λ)
  let b := fun i => (⟨y i,hy i⟩ : ↥Λ)
  refine (reading a b _).le.trans (le_trans ?_ (reading a b _).symm.le)
  have hd : 0 ≤ t / T R := by
    unfold temperature at hβ
    linarith only [hβ.2]
  rw [free_unique hν NonGaussian.Threshold.free_at_chi,readings,readings,Dose.table_eq]
  exact tilt_limit hd hβ.1 (incidentBonds Λ) (signal a b)

theorem error (hν : IsFreeBoundaryState betaChi ν)
    (hβ : temperature betaChi T R t ∈ Set.Icc 0 betaChi)
    (hr : 0 < r) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hx : ∀ i, x i ∈ box R) (hy : ∀ i, y i ∈ box R)
    (h : ∀ i j, r * spinTwoPoint (row T t R) (y j - x i) ≤ D)
    (ha : r * arm betaChi (box (M*R)) 0 ^ 2 ≤ A) :
    |r^k * corr (table ν T (M+1) R t) (signal x y) - r^k * corr (row T t R) (signal x y)| ≤
      A * loss (D+A) k := by
  have hx' := fun i => inside M (hx i)
  have hy' := fun i => inside M (hy i)
  rw [abs_of_nonneg (sub_nonneg.mpr
    (mul_le_mul_of_nonneg_left (table_lower hν hβ hx' hy') (pow_nonneg hr.le _))),
    sub_le_iff_le_add']
  refine (mul_le_mul_of_nonneg_left (table_upper hν hβ.1 hx' hy') (pow_nonneg hr.le _)).trans
    ((box_bound hβ hr hD hA hx hy h ha).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left (lower hβ.1 hx' hy') (pow_nonneg hr.le _)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
