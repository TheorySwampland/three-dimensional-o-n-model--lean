module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Count.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Mean

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Divide the fixed-height avoiding mass by a uniform lower
two-point bound at the separation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return

open Filter Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical (pointDecayConstant pointDecayConstant_pos)
open NonGaussian (betaChi twoPoint)
open NonGaussian.Threshold (axial axial_pos)
open Equator.Arm.Opening.Guard
open Equator.Window.Bridge (miss miss_bounds)
open Stress.Fixed.Construction.Displacement

variable {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem normalize (hν : IsFreeBoundaryState betaChi ν) :
    ∃ κ > (0:ℝ), ∀ B : ℕ, 1 ≤ B → ∃ K > (0:ℝ), ∀ s h : ℕ, 1 ≤ s → 1 ≤ h →
      ∀ {U V : Finset Site} {o p : Site} {z z' : ℤ},
        0 < z → 0 < z' → U ⊆ move o (box (B*s)) → V ⊆ move o (box (B*s)) →
        (∀ x ∈ U, x 0 = z) → (∀ y ∈ V, y 0 = -z') → (∀ x ∈ U, ∀ y ∈ V, (s:ℝ) ≤ ‖y-x‖) →
        ∀ᶠ Λ : Finset Site in atTop,
          (∑ x ∈ U, ∑ y ∈ V, miss ν (record p h Λ) x y Λ) ≤
            K * (s:ℝ)^4 * ((h:ℝ)/s)^(2+κ) := by
  obtain ⟨C,hC,κ,hκ,hdecay⟩ := decay hν
  obtain ⟨A₀,hA₀,hregular⟩ := Equator.Window.Bridge.Mesh.regular hν Current.bounded_twist
  refine ⟨κ,hκ,fun B _ => ?_⟩
  obtain ⟨c,hc,hc'⟩ := Record.Axis.density_lower hν (by norm_num : (1:ℝ) ≤ 3/2) hA₀ hregular (6*B)
  let D := pointDecayConstant/c
  have hD : 0 < D := div_pos pointDecayConstant_pos hc
  let K := 2*D*C*(2:ℝ)^κ*(4*(B:ℝ)+1)^2*9
  refine ⟨K,by unfold K; positivity,?_⟩
  intro s h hs hh U V o p z z' hz hz' hU hV hu hv hsep
  let P : ℝ := ↑((4*(B*s)+1)^2:ℕ)
  let Q : ℝ := ↑((2*h+1)^2:ℕ)
  let T := (h:ℝ)/s
  let A := P*Q*(C*((↑(2*h:ℕ):ℝ)/s)^κ)
  have hA : 0 < A := by unfold A P Q; positivity
  have hT : 0 < T := by unfold T; positivity
  have hax := axial_pos hν s
  have hpoint (x : Site) (hx : x ∈ U) (y : Site) (hy : y ∈ V) :
      axial ν s ≤ D * twoPoint ν (y-x) := by
    have hdiff : y-x ∈ box (B*s+B*s) := by
      rw [← sub_sub_sub_cancel_right y x o]
      exact Hole.box_sub (Hole.mem_cube.mp (hV hy)) (Hole.mem_cube.mp (hU hx))
    have hl1 := NonGaussian.Charge.Cube.l1_le hdiff
    rw [show 3*(B*s+B*s) = 6*B*s by ring] at hl1
    have hlow := (hc' s hs).trans (NonGaussian.Charge.twoPoint_axis_le hν hl1)
    refine (Record.Axis.regular_upper (NonGaussian.Qualification.regular hν) hs).trans ?_
    calc
      _ = D*(c * NonGaussian.Threshold.boxDensity ν s) := by unfold D; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hD.le
  have hsep' := separated (p := p) hν hC hκ hdecay hz hz' hU hV hu hv hs hh hsep
    (mul_pos hA hax)
  have hP : P ≤ (4*(B:ℝ)+1)^2*(s:ℝ)^2 := by
    have h₁ : (4:ℝ)*((B:ℝ)*s)+1 ≤ (4*(B:ℝ)+1)*s := by
      nlinarith only [show (1:ℝ) ≤ s from Nat.one_le_cast.mpr hs]
    unfold P
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ 2
  have hQ : Q ≤ 9*(h:ℝ)^2 := by
    have h₁ : (2:ℝ)*h+1 ≤ 3*(h:ℝ) := by
      linarith only [show (1:ℝ) ≤ h from Nat.one_le_cast.mpr hh]
    unfold Q
    push_cast
    simpa only [mul_pow,show (3:ℝ)^2 = 9 by norm_num] using pow_le_pow_left₀ (by positivity) h₁ 2
  have hscale : ((↑(2*h:ℕ):ℝ)/s)^κ = (2:ℝ)^κ*T^κ := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hT.le]
    congr 1
    simp only [T,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
  have hsq : (h:ℝ)^2 = (s:ℝ)^2*T^2 := by
    rw [← mul_pow]
    congr 1
    dsimp only [T]
    field_simp [show (s:ℝ) ≠ 0 by positivity]
  have hcost : 2*D*A ≤ K*(s:ℝ)^4*T^(2+κ) := by
    calc
      _ = (2*D*C*(2:ℝ)^κ) * (P*Q) * T^κ := by unfold A; rw [hscale]; ring
      _ ≤ (2*D*C*(2:ℝ)^κ) * ((4*(B:ℝ)+1)^2*(s:ℝ)^2 * (9*(h:ℝ)^2)) * T^κ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul hP hQ (by unfold Q; positivity) (by positivity))
            (by positivity)) (Real.rpow_nonneg hT.le _)
      _ = _ := by rw [hsq,Real.rpow_add hT,Real.rpow_two]; unfold K; ring
  filter_upwards [hsep'] with Λ hΛ
  have hΛ' : (∑ x ∈ U, ∑ y ∈ V, miss ν (record p h Λ) x y Λ * twoPoint ν (y-x)) ≤
      2*A*axial ν s := hΛ.trans_eq (by dsimp only [A,P,Q]; ring)
  have hweighted : (∑ x ∈ U, ∑ y ∈ V, miss ν (record p h Λ) x y Λ) * axial ν s ≤
      D*(∑ x ∈ U, ∑ y ∈ V, miss ν (record p h Λ) x y Λ * twoPoint ν (y-x)) := by
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [sum_mul,mul_sum]
    refine sum_le_sum fun y hy => ?_
    exact (mul_le_mul_of_nonneg_left (hpoint x hx y hy) ((miss_bounds hν _ _ _ _).1)).trans_eq
      (by ring)
  exact (le_of_mul_le_mul_right
    (hweighted.trans ((mul_le_mul_of_nonneg_left hΛ' hD.le).trans_eq (by ring))) hax).trans hcost

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return
end
