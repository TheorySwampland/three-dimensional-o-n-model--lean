module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Power
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Power.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Grid
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Frame

/-! At a fixed continuum scale the starting lattice mesh can depend on
the scale. The exponent and all constants are independent of it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate


open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (twoPoint betaChi)
open NonGaussian.Dipole (corr)
open NonGaussian.Bridge.Arm
open Thermal.Infrared.Replica.Matching (charge)
open Angular.Lattice (gap gap_one)
namespace Response

variable {I : Type} {α C : ℝ}

open NonGaussian.Threshold (axial axial_antitone axial_nonneg)
open Equator.Rigid (Measured)
open Stress.Shear.Net.Quadrature (tile)
open Equator.Law (dimension)
open Wall.Read (gain)

variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2}

private theorem enlarged {r : ℝ} (hr : 0 < r) (hl : 0 < α) :
    1 + (r/2)^(-α) ≤ (2:ℝ)^α * (1 + r^(-α)) := by
  rw [Real.div_rpow hr.le zero_le_two,Real.rpow_neg zero_le_two,div_inv_eq_mul,mul_add,
    mul_one,mul_comm ((2:ℝ)^α) (r^(-α))]
  exact add_le_add_left (Real.one_le_rpow one_le_two hl.le) _

theorem scaled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (h : Realizes ν S f u Q) (hh : 0 < gain Q) :
    ∃ α C : ℝ, 0 < α ∧ α < 3/2 ∧ 0 < C ∧ ∀ s : Spacing, ∀ᶠ i in atTop,
      let a := reciprocal (u i) (h.pos i)
      let b := gain Q * (probeUnit ν S f a).val * s.val ^ dimension f Q
      ∀ x y : Point 2, x ≠ y → b*b*twoPoint ν
        (tile a (s.val • x) - tile a (s.val • y)) ≤ C * gap α x y := by
  obtain ⟨η,hg⟩ := Equator.Rigid.Growth.of_twist hν Current.bounded_twist
  obtain ⟨_,D,_,hD,hd⟩ := hg.powers
  obtain ⟨A,hA,ha⟩ := Equator.Rigid.point hν
  obtain ⟨B,hB,hb⟩ := Wall.Read.Word.moment_axis hν hS hf hw h hh
  let α := 3/2-η
  have hα : 0 < α := by unfold α; linarith only [hg.small]
  refine ⟨α,A*D*(8:ℝ)^α*(2:ℝ)^α*B,hα,by unfold α; linarith only [hg.gap],
    by positivity,fun s => ?_⟩
  have hs := s.property
  have ht : Tendsto (fun i => s.val * (u i:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp h.strict.tendsto_atTop).const_mul_atTop hs
  filter_upwards [hb s,ht.eventually (eventually_ge_atTop 1)] with i hi hu
  intro a b x y hxy

  let z := tile a (s.val • x) - tile a (s.val • y)
  let n := ⌈s.val * (u i:ℝ)⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by linarith only [hu])
  have h' : b*b*axial ν n ≤ B := by
    simpa only [b,n,a,Wall.Read.Word.scale,reciprocal,div_inv_eq_mul] using hi
  obtain ⟨k,hk,hk',hz⟩ := ha z
  have hp := radius_pos (sub_ne_zero.mpr hxy)
  have hl : (n:ℝ) * (radius (x-y)/2) ≤ 8 * (k:ℝ) := by
    have he : (n:ℝ) ≤ 2 * (s.val * u i) := by
      have hh' : (n:ℝ) < s.val * (u i:ℝ) + 1 :=
        Nat.ceil_lt_add_one (by linarith only [hu])
      linarith only [hh',hu]
    have h₀ : 1 ≤ (k:ℝ) := Nat.one_le_cast.mpr hk
    have ht' : (u i:ℝ) * radius (s.val • x - s.val • y) ≤ 2 * (‖z‖+2) :=
      Lattice.Power.separation (h.pos i) _ _
    rw [← smul_sub,radius_smul hs.le] at ht'
    linarith only [ht',h₀,hk',mul_le_mul_of_nonneg_right he hp.le]
  have hx := Lattice.Power.ratio hα (half_pos hp) hk hn hl
  have he := hx.trans (mul_le_mul_of_nonneg_left (enlarged hp hα) (by positivity))
  have hm := (hd (min k n) n (le_min hk hn) (min_le_right ..)).2
  have hh' := (axial_antitone hν (min_le_left k n)).trans hm
  have hu' := hh'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hD.le) (axial_nonneg hν _))
  have h₁ := hz.trans (mul_le_mul_of_nonneg_left hu' hA.le)
  refine (mul_le_mul_of_nonneg_left h₁ (mul_self_nonneg b)).trans ?_
  have hc : 0 ≤ gap α x y := zero_le_one.trans (gap_one ..)
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h' (show 0 ≤ A*D*(8:ℝ)^α*(2:ℝ)^α by positivity)) hc)
  unfold gap
  ring

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
