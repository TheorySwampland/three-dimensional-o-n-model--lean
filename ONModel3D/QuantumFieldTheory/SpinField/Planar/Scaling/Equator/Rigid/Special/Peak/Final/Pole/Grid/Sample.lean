module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RareSum
import Mathlib.Tactic.Positivity

/-! Realize the lattice spin by a smooth sensor with support strictly below one grid step. -/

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
open Probe.Box (weights)
open Collision (UnitFn)

def loc (t : ℝ) (i : Site) : Point 2 :=
  OrderedPhase.samplePoint (inverseMesh (mesh (width t))) i

theorem loc_norm (t : ℝ) (i : Site) : ‖loc t i‖ = ‖i‖ / width t := by
  rw [loc,samplePoint_inverseMesh]
  refine (norm_sample_site (mesh (width t)) i).trans ?_
  rw [mesh_val (width_pos _),inv_mul_eq_div]

theorem loc_zero (t : ℝ) : loc t 0 = 0 := norm_eq_zero.mp (by rw [loc_norm,norm_zero,zero_div])

def coeff (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ)
    (f : Point 2 → ℝ) (i : Site) := scale ν t * f (loc t i)

theorem compact {f : RealTest} (hf : HasCompactSupport ⇑f)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : Local (coeff ν t f) := by
  obtain ⟨N,hN⟩ := OrderedPhase.exists_sample_box (inverseMesh (mesh (width t))) f hf
  exact ⟨box N,fun i hi => mul_eq_zero_of_right _ (hN i hi)⟩

theorem coeff_nonneg {f : RealTest} (hf : Collision.Window f)
    (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : ℝ) : 0 ≤ coeff ν t f :=
  fun i => mul_nonneg (scale_pos ν t).le (hf.2 (loc t i))

theorem restrict_coeff (ν : ProbabilityMeasure (SpinConfiguration 2))
    (t : ℝ) (Λ : Finset Site) (f : RealTest) :
    restrict Λ (coeff ν t f) = weights (fieldUnit ν t) (mesh (width t)) Λ f := by
  funext i
  rw [restrict,coeff,scale,← scale_eq]
  rfl

theorem point_gap (t : ℝ) {i : Site} (hi : i ≠ 0) :
    (width t:ℝ)⁻¹ ≤ radius (loc t i) := by
  have hn : 1 ≤ ‖i‖ := by
    obtain ⟨n,h⟩ := StatisticalMechanics.PhaseDiagram.Scalar.exists_distance i
    rw [dist_zero_right] at h
    have h₀ : n ≠ 0 := fun h' => hi (norm_eq_zero.mp (by rw [h,h',Nat.cast_zero]))
    rw [h]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h₀
  refine le_trans ?_ (Collision.norm_le_radius _)
  rw [loc_norm,← one_div]
  exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)

theorem half_cell (t : ℝ) : 0 < (width t:ℝ)⁻¹/2 :=
  half_pos (inv_pos.mpr (Nat.cast_pos.mpr (width_pos t)))

def singleTest (t : ℝ) : RealTest :=
  (width t:ℝ)^3 • roundTest 0 (s := 0) le_rfl (half_cell t)

theorem single_window (t : ℝ) : Collision.Window (singleTest t) :=
  scale_window (by positivity) (roundTest_window 0 le_rfl (half_cell t))

theorem single_zero (t : ℝ) (x : Point 2) (hx : 1 < ‖x‖) : singleTest t x = 0 := by
  have he : 2*((width t:ℝ)⁻¹/2) ≤ radius x := by
    rw [two_mul,add_halves]
    exact (inv_le_one_of_one_le₀ (show (1:ℝ) ≤ width t by exact_mod_cast width_pos t)).trans
      (hx.le.trans (Collision.norm_le_radius x))
  change (width t:ℝ)^3 * roundTest 0 (s := 0) le_rfl (half_cell t) x = 0
  rw [roundTest_zero _ _ _ he,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
