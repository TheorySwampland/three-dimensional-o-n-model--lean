module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Term
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A uniform power one majorant for the change of the axial unit. This bound remains valid down to a single lattice step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric StatisticalMechanics
open Equator.Rigid (axialUnit axialUnit_exact normalizedKernel normalizedLaw Measured Growth)
open Thermal.Dose (arm)
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous
  hole hole_subset)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable integral_gibbsAverage_mul coordinate_bounded)
open Stress.Fixed.Construction.ContactGrid (spinWord spinWord_bounded)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {ρ R Δ : ℝ} {n : ℕ}
    {O : Set (Point 2)} {Y : Field 2 → ℝ} {a b : Spacing} {u : Site} {d : Fin 2}

theorem axial_ratio (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ a b : Spacing, meshRadius b ≤ meshRadius a →
      (axialUnit hν a).val ≤
        C * ((meshRadius a : ℝ) / meshRadius b) * (axialUnit hν b).val := by
  obtain ⟨η,hg⟩ := Growth.of_twist hν Current.bounded_twist
  obtain ⟨_,C,_,hC,h⟩ := hg.powers
  refine ⟨Real.sqrt C,Real.sqrt_pos.mpr hC,fun a b hab => ?_⟩
  let r := (meshRadius a:ℝ) / meshRadius b
  have hr : 1 ≤ r := (one_le_div (Nat.cast_pos.mpr (meshRadius_pos b))).mpr
    (Nat.cast_le.mpr hab)
  have he : axial ν (meshRadius b) ≤ C * r^2 * axial ν (meshRadius a) := by
    refine (h _ _ (meshRadius_pos b) hab).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC.le) (axial_pos hν _).le)
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith only [hg.gap])
  apply le_of_sq_le_sq _ (mul_nonneg
    (mul_nonneg (Real.sqrt_nonneg C) (zero_le_one.trans hr)) (axialUnit hν b).property.le)
  apply le_of_mul_le_mul_right _ (half_pos (axial_pos hν (meshRadius a)))
  rw [axialUnit_exact hν a,mul_pow,mul_pow,Real.sq_sqrt hC.le]
  rw [← axialUnit_exact hν b]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he zero_le_two)
    (sq_nonneg (axialUnit hν b).val)).trans_eq ?_
  dsimp only [r]
  ring

def inverseIndex (r : ℕ) (hr : 1 ≤ r) : Spacing :=
  ⟨(r:ℝ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr hr)⟩

theorem index_mesh (r : ℕ) (hr : 1 ≤ r) : meshRadius (inverseIndex r hr) = r := by
  have hb : (inverseIndex r hr).val ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hr)
  rw [meshRadius_eq_floor hb]
  change ⌊(r:ℝ)⁻¹⁻¹⌋₊ = r
  rw [inv_inv,Nat.floor_natCast]

theorem mesh_small (a : Spacing) (ha : a.val ≤ 1) : a.val * meshRadius a ≤ 1 := by
  rw [meshRadius_eq_floor ha,← le_div_iff₀' a.property,one_div]
  exact Nat.floor_le (inv_pos.mpr a.property).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
