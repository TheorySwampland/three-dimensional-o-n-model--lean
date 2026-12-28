module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.History
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Kernel.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Rotor

/-! Transfer the averaged three-point lower bound to the planar
character normalization. The sole growth input is a relative lower
power for the actual second-charge sum at dyadic radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split

open MeasureTheory NonGaussian Threshold Qualification StatisticalMechanics
open IntegerCharge.Growth.History (State)
open PhaseDiagram
open Decay.Growth (table labels table_flip table_double charge_one)
open Decay.Tensor (shell)
open Critical.Charge (coord)
open scoped ComplexConjugate

variable {ν : State} {δ A : ℝ}

private theorem point (s : Spin 2) : (XY.point s : ℂ) = coord 0 1 s := by
  apply Complex.ext
  · simpa [XY.re,coord] using FixedCenter.Large.Plane.re_point s
  · simpa [XY.im,coord] using FixedCenter.Large.Plane.im_point s

theorem table_four (ν : State) (u v x y : Site) :
    table 0 1 ν {u,v} {x,y} = Bridge.fourPoint ν u v x y := by
  rw [Decay.Growth.Chain.table_eq,Bridge.fourPoint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only [labels,Multiset.insert_eq_cons,Multiset.map_cons,Multiset.prod_cons,
    Multiset.map_singleton,Multiset.prod_singleton,XY.re,div_eq_mul_inv,Circle.coe_mul,
    Circle.coe_inv_eq_conj,map_mul,point]

theorem double_eq (hν : IsFreeBoundaryState betaChi ν) :
    Decay.double 0 1 ν = amplitude ν := by
  funext r
  unfold Decay.double amplitude
  congr 1
  have he := table_double (i := 0) (j := 1) (state_of_free hν).stationary 0 (Decay.axis r)
  rw [sub_zero,table_flip,table_four] at he
  rw [← he]
  simp only [Bridge.fourPoint,Charge.axial,Charge.kernel,Decay.axis,sq,div_mul_div_comm]

theorem axial_eq (hν : IsFreeBoundaryState betaChi ν) :
    Decay.axial 0 1 ν = axial ν := by
  funext r
  have hb := state_of_free hν
  rw [Decay.axial,charge_one hb.stationary hb.isotropic]
  change 2 / ((2 : ℕ) : ℝ) * axial ν r = axial ν r
  norm_num

/-- At exponent two a single record constant works on every dyadic radius. -/
theorem records (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℕ, Decay.IsRecord (amplitude ν) 2 B (2^j) := by
  obtain ⟨B,hB,hb⟩ := Scaling.Record.Axis.harmonic_history hν hδ hA
  refine ⟨B,hB,fun j r hr hrR => ?_⟩
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have h := hb _ (hy j) r hr hrR
  rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity),inv_div] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr').mpr (Nat.cast_le.mpr hrR))
      (by linarith only [hδ])) hB.le) (amplitude_pos hν _).le)

theorem shell_lower (hν : IsFreeBoundaryState betaChi ν)
    (hδ : 0 < δ) (hA : 1 ≤ A)
    (hy : ∀ j : ℕ, Charge.Regular (Charge.mass ν) δ A (2^j)) :
    ∃ a : ℝ, 0 < a ∧ ∃ L : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ,
      ∀ j : ℕ, R₀ ≤ 2^j →
        c * ((2 : ℝ)^j)^6 * axial ν (2^j) * amplitude ν (2^j) ≤
          ∑ x ∈ shell a L (2^j), ∑ y ∈ shell a L (2^j), Bridge.fourPoint ν x y 0 0 := by
  obtain ⟨B,_,hr⟩ := records hν hδ hA hy
  obtain ⟨a,ha,L,c,hc,R₀,ht⟩ := Decay.Growth.triple_average (state_of_free hν)
    (i := 0) (j := 1) (by decide) (by norm_num : (0:ℝ) ≤ 2) (by norm_num) B
  rw [double_eq hν, axial_eq hν] at ht
  refine ⟨a,ha,L,c,hc,R₀,fun j hj => ?_⟩
  simpa only [Nat.cast_pow,Nat.cast_two,Decay.Growth.triple,table_flip 0 1 ν {0,0},
    table_four] using ht _ hj (hr j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Split
