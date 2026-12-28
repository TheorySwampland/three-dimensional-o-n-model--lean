module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Peak

/-! On any dyadic susceptibility peak the free dipole with one
endpoint at the center pays for a fixed fraction of the density.
The volume threshold may depend on the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge
open Thermal.Length Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Current.Twist.Row.Jump (four_formula)
open Filter
open Thermal.Length.Weak.Exterior (arm arm_pos rim DipoleFloor signal)
open Thermal.Ring (patches)
open Thermal.Ring.Lattice.Certificate (echo)
open Stress.Fixed.Construction.WallGate (ExteriorPin)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open NonGaussian.Qualification (amplitude)
open Critical (mem_box_norm)
open NonGaussian.Threshold (betaChi_pos)

def critical : Thermal.Length.Band :=
  ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩

theorem floor :
    ∃ c : ℝ, 0 < c ∧ ∀ (i : ℕ), Peak betaChi i → ∀ v ∈ box (3*2^i),
      ∀ᶠ M : ℕ in atTop, ∀ x y : ↥(box M), x.val = 0 → y.val = v →
        c * level betaChi (2^i)^2 ≤
          response (freeGraph betaChi_pos.le (box M)) 1 x y := by
  obtain ⟨d,hd,hh⟩ := Weak.Peak.enlarged 3
  have hb : betaChi ∈ Set.Ioc 0 betaChi := ⟨betaChi_pos,le_rfl⟩
  refine ⟨d/2,half_pos hd,fun i hp v hv => ?_⟩
  have hlt : d/2 * level betaChi (2^i)^2 < spinTwoPoint (XY.freeState betaChi) (v-0) := by
    rw [sub_zero]
    refine (mul_lt_mul_of_pos_right (half_lt_self hd)
      (pow_pos (level_pos hb (one_le_pow₀ one_le_two)) 2)).trans_le ?_
    rw [level_sq hb]
    exact hh critical i hp v hv
  filter_upwards [(tendsto_freeResponse betaChi_pos.le eventually_subset_box 0 v).eventually_const_lt hlt] with M hM
  intro x y hx hy
  rw [← hx,← hy,freeResponse,dite_eq_left ⟨x.property,y.property⟩] at hM
  exact hM.le

theorem point (j : ℕ) : ∃ v : Site, v ∈ box (3*2^(j+1)) ∧ v ∉ box (2^j) := by
  refine ⟨Pi.single 0 ((2^(j+1):ℕ):ℤ),?_⟩
  rw [mem_box_norm,mem_box_norm,Pi.norm_single,Int.norm_natCast]
  have hh : 0 < (2:ℕ)^j := by positivity
  rw [Nat.cast_le, Nat.cast_le, pow_succ]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
end
