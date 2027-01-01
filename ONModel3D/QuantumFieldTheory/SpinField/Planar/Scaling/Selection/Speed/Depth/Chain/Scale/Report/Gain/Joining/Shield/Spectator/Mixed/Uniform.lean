module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed.Radius
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Bound the same resampled coordinate uniformly down to and including the case of colliding lattice sites. -/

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

variable {r : ℕ} {t C K : ℝ}

theorem uniform (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K > (0:ℝ), ∀ (a : Spacing), a.val ≤ 1 → ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ x i σ,
      |(axialUnit hν a).val * shade (cut a t) x i σ| ≤ K / t := by
  obtain ⟨C,hC,hc⟩ := axial_ratio hν
  obtain ⟨K,hK,hk⟩ := shade_bound hν
  refine ⟨C*2*K,by positivity,?_⟩
  intro a ha t ht x i σ
  let r := cut a t
  let b := inverseIndex (max 1 r) (by omega)
  have hb : meshRadius b = max 1 r := index_mesh _ _
  have hr : meshRadius b ≤ meshRadius a :=
    hb.trans_le (max_le (meshRadius_pos _) (cut_mesh ha ht.2))
  let z := (meshRadius a:ℝ) / meshRadius b
  have hz : t*z ≤ 2 := by unfold z; rw [hb]; exact cut_rate ha
  rw [le_div_iff₀' ht.1,abs_mul,abs_of_pos (axialUnit hν a).property]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hc a b hr) (abs_nonneg (shade r x i σ))) ht.1.le
  refine h₁.trans ?_
  calc
    _ = C*(t*z)*((axialUnit hν b).val * |shade r x i σ|) := by unfold z; ring
    _ ≤ C*2*K := mul_le_mul (mul_le_mul_of_nonneg_left hz hC.le)
      (hk r x i σ) (mul_nonneg (axialUnit hν b).property.le (abs_nonneg _)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Mixed
end
