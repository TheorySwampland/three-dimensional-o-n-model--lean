module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Clamp

/-! A normalized conditional column gives the physical reference
state and all of its local cell insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State)
open InnerProductSpace (rankOne norm_rankOne)

structure Column (S : Mask h) where
  wave : Outer S → Space S
  measurable : AEStronglyMeasurable wave (prior (Rim S))
  unit : ∀ z, ‖wave z‖ = 1

namespace Column

variable {S : Mask h} (u : Column S)

def project : Operator S where
  op z := rankOne ℝ (u.wave z) (u.wave z)
  measurable := by
    have hc : Continuous (fun x : Space S => rankOne ℝ x x) :=
      (rankOne ℝ).continuous.clm_apply continuous_id
    exact hc.comp_aestronglyMeasurable u.measurable
  bound z := by rw [norm_rankOne,u.unit,one_mul]

def reference (hh : 1 ≤ h) : State := actual hh u.project origin

def amplitude (hh : 1 ≤ h) (p : Base S) : ℝ :=
  ⟪u.wave p.2,rim S hh origin p⟫_ℝ

theorem reference_ae (hh : 1 ≤ h) :
    ∀ᵐ p ∂law S, rim S hh (u.reference hh) p = u.amplitude hh p • u.wave p.2 := by
  filter_upwards [actual_ae hh u.project origin] with p hp
  rw [reference,hp]
  rfl

theorem square (hh : 1 ≤ h) :
    ∀ᵐ p ∂law S, ‖rim S hh (u.reference hh) p‖^2 = u.amplitude hh p ^ 2 := by
  filter_upwards [u.reference_ae hh] with p hp
  rw [hp,norm_smul,u.unit,mul_one,Real.norm_eq_abs,sq_abs]

theorem rank_measurable {A E J : Type} [MeasurableSpace A] {μ : Measure A}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : A → J → E} {w : A → E}
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ) (j : J) :
    AEStronglyMeasurable (fun z => rankOne ℝ (v z j) (w z)) μ := by
  have hc : Continuous fun t : (J → E) × E => rankOne ℝ (t.1 j) t.2 :=
    ((rankOne ℝ).continuous.comp ((continuous_apply j).comp continuous_fst)).clm_apply
      continuous_snd
  exact hc.comp_aestronglyMeasurable (hv.prodMk hw)

def place {J : Type} (c : Cells S J) (j : J) : Operator S where
  op z := rankOne ℝ ((c.bin z).cell j) (u.wave z)
  measurable := rank_measurable c.measurable u.measurable j
  bound z := by
    rw [norm_rankOne,u.unit,mul_one]
    exact (c.bin z).bound j

theorem place_ae {J : Type} (c : Cells S J) (j : J) (hh : 1 ≤ h) :
    ∀ᵐ p ∂law S, rim S hh (actual hh (u.place c j) origin) p =
      u.amplitude hh p • (c.bin p.2).cell j := by
  filter_upwards [actual_ae hh (u.place c j) origin] with p hp
  rw [hp]
  rfl

end Column
end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
