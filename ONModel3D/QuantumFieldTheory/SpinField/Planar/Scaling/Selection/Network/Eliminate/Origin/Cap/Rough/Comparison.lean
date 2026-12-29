module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Trim.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Quadratic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Critical MeasureTheory NonGaussian Stress Stress.Fixed Stress.Fixed.Construction
open StatisticalMechanics
open Stress.Multiple.Expansion.Window (Block)
open Stress.Fixed.Gap.Report (Outside)
open Stress.Fixed.Construction.ContactGrid
open Point.Trim (sample)
open QFTInfra.Foundation

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {R : ℝ}

theorem position_lt {a : Spacing} {r : ℕ} (ha : 16 * (a.val * (r : ℝ)) < R)
    {x : Site} (hx : x ∈ box (8 * r)) : radius (position a x) < R := by
  have hz : position a 0 = 0 := by funext i; simp [position]
  have hn : ‖position a x‖ ≤ a.val * ‖x‖ := by
    simpa only [hz, dist_zero_right] using dist_position_le a x 0
  have hx' := mem_box_norm.mp hx
  push_cast at hx'
  have h := Collision.Ring.radius_le_two_norm (position a x)
  exact h.trans_lt (by nlinarith only [hn, ha, mul_le_mul_of_nonneg_left hx' a.property.le])

/-- The same nonnegative envelope controls the full law and every
exterior free law, at an arbitrary physical radius. -/
theorem comparison (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {q : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ} (hq : Outside q r ∨ q = ν)
    (z : Spacing → Spacing) {a : Spacing} (ha : 16 * (a.val * (r : ℝ)) < R)
    (b : Block) (hb : b.compact) (hout : ∀ j y, y ∈ tsupport ⇑(b.f j) → R < radius y)
    {g : Fin b.n → RealTest} (hg : ∀ j, HasCompactSupport ⇑(g j))
    (hdom : ∀ j y, |b.f j y| ≤ g j y) :
    (∫ σ, sample S z a b σ ∂q.toMeasure) ≤
      mixedMoment (law ν S z a) (fun j => componentTest (N := 2) 0 (g j)) := by
  have he : (∫ σ, sample S z a b σ ∂q.toMeasure) = mixedMoment (law q S z a) b.tests := by
    rw [law, (lattice_scaled hS z).mixedMoment_map]
    rfl
  rw [he, show b.tests = (fun j => componentTest (N := 2) (b.l j) (b.f j)) from rfl,
    magnetic_moment q hS z a b.l hb]
  refine LE.le.trans_eq ?_ (magnetic_moment ν hS z a (fun _ : Fin b.n => 0) hg).symm
  simp only [spinGrid, one_mul, gridSum]
  refine Summable.tsum_le_tsum (fun y => ?_)
    (summable_weight a (compact_magneticWeight hb) _) (summable_weight a (compact_magneticWeight hg) _)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg a.property.le _)
  have hk := spinKernel_nonneg (NonGaussian.Threshold.reflected hν).2.2 z a (fun _ : Fin b.n => 0) y
  have hw : |magneticWeight b.f (position a ∘ y)| ≤ magneticWeight g (position a ∘ y) := by
    rw [magneticWeight, magneticWeight, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => hdom j _
  by_cases he : magneticWeight b.f (position a ∘ y) = 0
  · rw [he, zero_mul]
    exact mul_nonneg ((abs_nonneg _).trans hw) hk
  have hy (j : Fin b.n) : y j - 0 ∉ box (8 * r) := by
    rw [sub_zero]
    intro hj
    have hne : b.f j (position a (y j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp he j (Finset.mem_univ j)
    exact (hout j _ (subset_tsupport _ hne)).not_gt (position_lt ha hj)
  have hker : |spinKernel q z a b.l y| ≤ spinKernel ν z a (fun _ => 0) y := by
    rcases hq with ⟨φ, hφ, hq'⟩ | rfl
    · exact spinKernel_outside_le hν hφ hq' hy z a b.l
    have ht := (isFreeBoundaryState_iff_tendsto betaChi q (fun _ => exterior 0)).mp hν
    refine spinKernel_volume_limit_le hν ht ?_ z a b.l
    exact Filter.eventually_all.mpr fun j => (eventually_subset_box {y j}).mono fun _ hj =>
      hj (Finset.mem_singleton_self _)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul hw hker (abs_nonneg _) ((abs_nonneg _).trans hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
