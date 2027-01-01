module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Sample
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The single-site test has unit grid mass and reproduces the centered physical spin exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

open QFTInfra.Foundation (radius)
open Probe.Box (weights axial axial_eq)
open Collision (UnitFn)

theorem singleTest_apply (t : ℝ) (x : Point 2) :
    singleTest t x = (width t:ℝ)^3 * roundTest 0 (s := 0) le_rfl (half_cell t) x := rfl

theorem zero_sample (t : ℝ) {i : Site} (hi : i ≠ 0) :
    singleTest t (loc t i) = 0 := by
  have hh : 2*((width t:ℝ)⁻¹/2) ≤ radius (loc t i) := by
    rw [two_mul,add_halves]
    exact point_gap t hi
  rw [singleTest_apply,roundTest_zero _ _ _ hh,mul_zero]

theorem center_sample (t : ℝ) : singleTest t (loc t 0) = (width t:ℝ)^3 := by
  have hh : radius (0:Point 2) ≤ (width t:ℝ)⁻¹/2 := by
    simp only [radius,Pi.zero_apply,sq,zero_mul,Finset.sum_const_zero,sqrt_zero]
    exact (half_cell t).le
  rw [singleTest_apply,loc_zero,roundTest_eq _ _ _ hh]
  simp [Probe.base]

theorem single_weights (t : ℝ) (z : UnitFn) (Λ : Finset Site) (i : ↥Λ) :
    weights z (mesh (width t)) Λ (singleTest t) i = (z (mesh (width t))).val * atSite Λ 0 i := by
  change (mesh (width t)).val^3 * _ * singleTest t (loc t i.val) = _
  by_cases hi : (0:Site) = i.val
  · rw [atSite,ite_eq_left hi,← hi,center_sample,mesh_val (width_pos _)]
    have hu : (0:ℝ) < width t := Nat.cast_pos.mpr (width_pos _)
    field_simp
  rw [atSite,ite_eq_right hi,zero_sample _ (Ne.symm hi),mul_zero,mul_zero]

theorem count (t : ℝ) : Count t (singleTest t) 1 := by
  intro z Λ
  simp only [single_weights,← Finset.mul_sum,one_mul]
  refine mul_le_of_le_one_right (z _).property.le ?_
  by_cases h : (0:Site) ∈ Λ
  · rw [atSite_eq h]
    simp [Pi.single_apply]
  have hx (i : ↥Λ) : atSite Λ 0 i = 0 := ite_eq_right (fun (he : (0:Site) = i.val) => h (he.symm ▸ i.property))
  simp [hx]

theorem center_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (t : ℝ) {q : RealTest} (hq : Collision.Window q) :
    center ν t (coeff ν t q) = Probe.mean (actual ν S t) q (singleTest t) := by
  apply tendsto_nhds_unique ((limit hν (compact hq.1 ν t) 0).div_const (amp ν t))
  refine (Probe.Box.axial_limit hν hS (fieldUnit ν t) (mesh (width t)) hq
    (single_window t)).congr' (.of_forall fun Λ => ?_)
  simp only [restrict_coeff,axial_eq,single_weights,fieldUnit]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
