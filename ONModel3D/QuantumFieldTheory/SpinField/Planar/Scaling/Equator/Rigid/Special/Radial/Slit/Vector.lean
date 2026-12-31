module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Limit
import Mathlib.Tactic.Positivity

/-! Lift a converging family of real forecasts to actual rows
of the complex Hilbert space. The selected rows may be cut off
outside the set where their norms are controlled. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested_le toWhole family)
open Equator.Plane.Bridge (Config)
open Axis.Purity (carry carry_le le_carry chosen chosen_spec reading rows_close wholes toWhole_real)
open Axis.Purity.Insert (Tame limit_inner physicalLimit)
open Axis.Dilation.Reality (rows whole limitAct limit_vector)
open Thermal.Exclusion.Detection.Positive.Cross renaming Space → PlaneSpace
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) ht

variable {x y : Hilbert hν (nested_le U hW) ht} {v : ℕ → Whole ν} {w : ℕ → PlaneSpace}
    {S : ℕ → Whole ν →L[ℂ] Whole ν}

set_option maxHeartbeats 600000 in
theorem lifted {z : Ultra.Space U (family ν)} (hy : limitAct (wholes ν) U z = z)
    (hv : ∀ᶠ i in U, (whole ν).act (v i) = v i)
    (hc : Tendsto (fun i => dist (carry hν (v i)) (Axis.Purity.reading hν ht i z)) U (𝓝 0)) :
    ∃ ξ : sections (family ν), vector U ξ = z ∧ ∀ᶠ i in U, ξ.val i = v i := by
  classical
  let η := chosen ht z
  have hη : vector U η = z := chosen_spec ht _
  have hr : vector U (rows (wholes ν) η) = vector U η := by
    rw [← limit_vector,hη,hy]
  have hk := hc.add (rows_close hr.symm)
  rw [zero_add] at hk
  have h₀ : Tendsto (fun i => ‖η.val i - v i‖) U (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hk
    filter_upwards [hv] with i hi
    have hb := le_carry hν (η.val i - v i)
    rw [map_sub,map_sub,hi,sub_sub_sub_cancel_right] at hb
    rw [dist_comm,dist_eq_norm]
    exact hb
  obtain ⟨C,hC⟩ := η.property
  let ξ : sections (family ν) := ⟨fun i => if ‖η.val i - v i‖ ≤ 1 then v i else η.val i,
    C+1,fun i => by
      dsimp only
      split
      · refine (norm_le_norm_sub_add (v i) (η.val i)).trans ?_
        rw [norm_sub_rev,add_comm]
        exact add_le_add (hC i) ‹_›
      exact (hC i).trans (le_add_of_nonneg_right one_pos.le)⟩
  have he : ∀ᶠ i in U, ξ.val i = v i :=
    (h₀.eventually_le_const zero_lt_one).mono fun _ hi => ite_eq_left hi
  refine ⟨ξ,?_,he⟩
  have hn := norm_vector U (η-ξ)
  have hz : Tendsto (fun i => ‖(η-ξ).val i‖) U (𝓝 0) := by
    refine h₀.congr' ?_
    filter_upwards [he] with i hi
    rw [Submodule.coe_sub,Pi.sub_apply,hi]
  have hh := norm_eq_zero.mp (tendsto_nhds_unique hn hz)
  rw [LinearMap.map_sub (Ultra.vector U (E := family ν)) η ξ,hη] at hh
  exact (sub_eq_zero.mp hh).symm

set_option maxHeartbeats 600000 in
theorem bridge (hS : Axis.Purity.Insert.Tame U S) (hy : limitAct (wholes ν) U (J y) = J y)
    (hv : ∀ᶠ i in U, (whole ν).act (v i) = v i)
    (hc : Tendsto (fun i => dist (carry hν (v i)) (Axis.Purity.reading hν ht i (J y))) U (𝓝 0))
    (hw : Tendsto (fun i => dist (w i) (Axis.Purity.reading hν ht i (J x))) U (𝓝 0))
    (he : ∀ᶠ i in U, ∀ z : Whole ν,
      ⟪carry hν z,carry hν (S i (v i))⟫_ℝ = (⟪z,S i (v i)⟫_ℂ).re) :
    Tendsto (fun i => ⟪w i,carry hν (S i (v i))⟫_ℝ) U (𝓝 (⟪x,physicalLimit hν hW ht S y⟫_ℂ).re) := by
  obtain ⟨ξ,hξ,hv'⟩ := lifted hν ht hy hv hc
  have ht' := limit_inner hν hW ht hS (chosen_spec ht (J x)) hξ
  have h₁ : Tendsto (fun i => ⟪Axis.Purity.reading hν ht i (J x),carry hν (S i (v i))⟫_ℝ)
      U (𝓝 (⟪x,physicalLimit hν hW ht S y⟫_ℂ).re) := by
    refine ((Complex.continuous_re.tendsto _).comp ht').congr' ?_
    filter_upwards [he,hv'] with i hi hv
    rw [Function.comp_apply,hv]
    exact (hi _).symm
  obtain ⟨C,hC⟩ := hS
  obtain ⟨B,hB⟩ := ξ.property
  have hd := hw.mul_const (C*B)
  rw [zero_mul] at hd
  refine h₁.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd)
  filter_upwards [hC,hv'] with i hi hv
  rw [dist_comm,Real.dist_eq,← inner_sub_left,dist_eq_norm,← hv]
  refine (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (carry_le hν _).trans (((S i).le_of_opNorm_le hi _).trans
    (mul_le_mul_of_nonneg_left (hB i) ((norm_nonneg (S i)).trans hi)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Screen
end
