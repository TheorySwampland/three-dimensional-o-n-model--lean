module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg.Ratio
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic

/-! Uniformly over the inner half of the cube, translate the reading
before predicting onto the fixed outer wall. The inner wall controls
every difference at the matching order. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg

open Filter PhaseDiagram QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Construction.Displacement (differences)
open Heated.Rigid.Truncate (high)
open Pairing (unit)
open NonGaussian (betaChi)

variable {β : ℝ}
local notation "ν" => XY.freeState β

open Planar.Stress.Fixed.Construction.Displacement (inBox_bounded)
open Planar.Stress.Fixed (IsBoundedObservable)
open QFTInfra.LatticeMaximalCorrelation renaming shift → moveRead

theorem moved_at (hν : Detect.Row β ν) (ha : Determinant.AxialPower β)
    (p m : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ k : Fin 2, ∀ I : List (Fin 3), I.length ≤ m →
      ∀ u ∈ box (r/2), high β p (moveRead u (differences I (fun σ => (σ 0).val k))) r ≤
        C * unit ν r / (r:ℝ)^I.length := by
  obtain ⟨C,hC,h⟩ := at_div hν ha 2 (by decide) p m hp
  obtain ⟨s₀,D,hD,hd⟩ := shifted
  refine ⟨D*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2*(s₀+m+1))] with r hr hr' k I hI u hu
  have hx : Continuous (fun σ : SpinConfiguration 2 => (σ 0).val k) := by fun_prop
  have hi := Transfer.differences_local hν
    (inBox_bounded ν (IsBoundedObservable.of_continuous hx) (supported k 0))
    I (by omega : 0 + I.length ≤ r/2)
  have hm := hd hν (r/2) r p _ u (by omega) (by omega) (by omega)
    (Critical.Cut.box_subset (by omega : r/2 ≤ r-r/2) hu) hp
    (Transfer.continuous_differences hx I) hi.dependsOn
  exact hm.trans ((mul_le_mul_of_nonneg_left (hr k I hI) hD.le).trans_eq (by ring))

theorem critical : Detect.Row betaChi (XY.freeState betaChi) :=
  ⟨⟨half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩,rfl⟩

theorem moved (p m : ℕ) (hp : 0 < p) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ k : Fin 2, ∀ I : List (Fin 3), I.length ≤ m →
      ∀ u ∈ box (r/2), high betaChi p (moveRead u (differences I (fun σ => (σ 0).val k))) r ≤
        C * unit (XY.freeState betaChi) r / (r:ℝ)^I.length :=
  moved_at critical Determinant.axial_power p m hp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Moment.Leg
