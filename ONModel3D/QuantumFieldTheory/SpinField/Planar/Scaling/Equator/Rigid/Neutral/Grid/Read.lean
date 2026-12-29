module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid.Clear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Unit
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! # Reading an integer lift along the original spacing sequence

Both words use the same integer multiplier for each spacing. The
axial unit thus depends only on the original mesh and state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open Stress.Fusion.Charge (signs coefficient)
open Reflect (plus minus)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {a : ℕ → Spacing}
variable {R m : ℕ} {x : Config 2 (m+m)} {X : Fin (m+m) → Site}

def raw (ν : State) {m : ℕ} (X : Fin (m+m) → Site) (k : ℕ) :=
  (siteMoment ν ((plus (signs m m)).map (fun i => k • X i))
    ((minus (signs m m)).map (fun i => k • X i))).re

def scale (R : ℕ) (a : Spacing) : ℕ := ⌊a.val⁻¹ / R⌋₊

private theorem diverges (hR : 0 < R) (ha : Vanishing a) :
    Tendsto (fun j => (a j).val⁻¹ / (R : ℝ)) atTop atTop :=
  (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ha,Eventually.of_forall fun j => (a j).property⟩)).atTop_div_const (Nat.cast_pos.mpr hR)

theorem scale_limit (hR : 0 < R) (ha : Vanishing a) :
    Tendsto (scale R ∘ a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (diverges hR ha)

theorem Lift.limit (hx : Lift R x X) (hR : 0 < R) (ha : Vanishing a) :
    Tendsto (fun j => Stress.position (a j) ∘ (fun i => scale R (a j) • X i)) atTop (𝓝 x) := by
  have ht := tendsto_nat_floor_div_atTop.comp (diverges hR ha)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun d => ?_
  have ht' := ht.mul_const (x i d)
  rw [one_mul] at ht'
  refine ht'.congr fun j => ?_
  change ((scale R (a j) : ℝ) / ((a j).val⁻¹ / (R:ℝ))) * x i d =
    (a j).val * (((scale R (a j) • X i) d : ℤ) : ℝ)
  rw [Pi.smul_apply,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast,hx i d,div_div_eq_mul_div,
    div_inv_eq_mul]
  ring

theorem Lift.read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hu : 0 < line Q 1) (hR : 0 < R) (hx : Lift R x X) (hi : Function.Injective x) :
    Tendsto (fun j => (axialUnit hν (a j)).val ^ (m+m) * raw ν X (scale R (a j))) atTop
      (𝓝 (entry Q x)) := by
  let Y (j : ℕ) := fun i => scale R (a j) • X i
  let f (j : ℕ) := Function.extend x (Y j) (fun _ => 0)
  have hf (j) : f j ∘ x = Y j := funext fun i => hi.extend_apply (Y j) (fun _ => 0) i
  unfold entry Reflect.channel
  refine (tendsto_finsetSum _ fun l _ =>
    (axialUnit_kernel hν hS hp ha hl hu l hi (hx.limit hR ha)).const_mul
      (coefficient (signs m m) l)).congr fun j => ?_
  have he := Reflect.channel_eq hν (axialUnit hν (a j)).val (f j) (signs m m) x
  simp only [Reflect.channel,Reflect.scaled,hf j] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Grid
end
