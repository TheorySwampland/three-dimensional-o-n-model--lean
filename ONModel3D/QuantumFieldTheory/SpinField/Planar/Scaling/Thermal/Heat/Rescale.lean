module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Consistency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Use the original temperature with a different magnetic unit
and separation mesh. Rounding the new integer lengths does not affect
the critical cluster, distance, or field multiplier. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Critical Collision Filter NonGaussian
open StatisticalMechanics.PhaseDiagram (spinTwoPoint)
open QFTInfra.Foundation (Point)
open Stress (position)
open Reheat (kernel)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u v : ℕ → ℕ}
    {t s Δ : ℝ} {P Q : FieldLaw 2} {X : Point 2}

theorem rescaled_integer (hu : Tendsto u atTop atTop) (hs : 0 < s) :
    ∃ v : ℕ → ℕ, (∀ i, 0 < v i) ∧ Tendsto v atTop atTop ∧
      Tendsto (fun i => (v i : ℝ)/u i) atTop (𝓝 s) := by
  let v (i : ℕ) := ⌊s * u i⌋₊ + 1
  have hn : Tendsto (fun i => (u i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hu
  have hv : Tendsto (fun i => (v i : ℝ)/u i) atTop (𝓝 s) := by
    simpa only [v,Nat.cast_add,Nat.cast_one,add_div,add_zero,Function.comp_apply] using
      ((tendsto_nat_floor_mul_div_atTop hs.le).comp hn).add (hn.const_div_atTop 1)
  refine ⟨v,fun _ => Nat.succ_pos _,?_,hv⟩
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (hv.pos_mul_atTop hs hn).congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with i hi
  exact div_mul_cancel₀ _ (Nat.cast_pos.mpr hi).ne'

/-- The site sequence is chosen on the new mesh, while the spin
state and its temperature are unchanged. -/
theorem rescaled_kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t)
    (hs : 0 < s) (hv : Tendsto (fun i => (v i : ℝ)/u i) atTop (𝓝 s))
    (hvp : ∀ i, 0 < v i)
    (hb : Tendsto (fun i => Bond.b ν S p (v i) / Bond.b ν S p (u i))
      atTop (𝓝 (s ^ (-Δ)))) (hX : X ≠ 0) {x : ℕ → Site}
    (hx : Tendsto (fun i => position (reciprocal (v i) (hvp i)) (x i)) atTop (𝓝 X)) :
    Tendsto (fun i => (probeUnit ν S p (reciprocal (v i) (hvp i))).val ^ 2 *
      spinTwoPoint (Reheat.row (Unit.T ν) t (u i)) (x i)) atTop
      (𝓝 (s ^ (2*Δ) * kernel P (s • X))) := by
  have hx' : Tendsto (fun i => position (reciprocal (u i) (h.pos i)) (x i))
      atTop (𝓝 (s • X)) := by
    refine (hv.smul hx).congr fun i => ?_
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,position,reciprocal]
    have hi : 0 < (v i : ℝ) := Nat.cast_pos.mpr (hvp i)
    have hj : 0 < (u i : ℝ) := Nat.cast_pos.mpr (h.pos i)
    field_simp
  have hβ := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ hi =>
    Length.in_band hi
  have hk := Reheat.tendsto_kernel hν hS hp (vanishing_reciprocal h.strict h.pos)
    hβ h.heated (smul_ne_zero hs.ne' hX) hx'
  have hr := hb.inv₀ (Real.rpow_pos_of_pos hs _).ne'
  rw [Real.rpow_neg hs.le,inv_inv] at hr
  rw [two_mul,Real.rpow_add hs,← sq]
  refine ((hr.pow 2).mul hk).congr fun i => ?_
  have hu := (probeUnit ν S p (reciprocal (u i) (h.pos i))).property
  simp only [Bond.b,dite_eq_left (hvp i),dite_eq_left (h.pos i),inv_div_inv,inv_div,
    div_pow,Reheat.row]
  rw [← mul_assoc,div_mul_cancel₀ _ (sq_pos_of_pos hu).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
