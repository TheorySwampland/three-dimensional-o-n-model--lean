module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Hankel

/-! Crossed matrix elements have bounded signed variation by
polarization against two diagonal Hankel sequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Filter MeasureTheory
open Reheat.Reconstruction
open Reheat.Reconstruction.Moment (step variation total Regular weight weight_pos weight_pow)
open scoped Topology
open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Insertion
open Stress.Insertion.Radial hiding step
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped InnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ a : ℝ} {x y : Space G Δ}

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
include hc hb

theorem polarize (x y : Space G Δ) (a : ℝ) (j k : ℕ) :
    step (sample a (x+y) (x+y)) j k = step (sample a x x) j k +
      step (sample a y y) j k + 2*step (sample a x y) j k ∧
    step (sample a (x-y) (x-y)) j k = step (sample a x x) j k +
      step (sample a y y) j k - 2*step (sample a x y) j k := by
  induction k generalizing j with
  | zero =>
    have hh := real_inner_comm y (flow G Δ (tick j) x)
    rw [flow_symm hc hb (tick_unit j)] at hh
    simp only [step,Function.iterate_zero_apply,sample,map_add,map_sub,inner_add_left,
      inner_sub_left,inner_add_right,inner_sub_right,hh]
    constructor <;> ring
  | succ k ih =>
    simp only [Moment.next,(ih _).1,(ih _).2]
    constructor <;> ring

theorem branch (ha : 0 ≤ a) (hx : x ∈ (Radial.Band G Δ a)ᗮ)
    (hy : y ∈ (Radial.Band G Δ a)ᗮ) (n j k : ℕ) :
    variation (sample a x y) n j k ≤
      (step (sample a x x) j k + step (sample a y y) j k)/2 := by
  induction n generalizing j k with
  | zero =>
    have hm := diagonal hc hb ha ((Radial.Band G Δ a)ᗮ.add_mem hx hy) k j
    have hn := diagonal hc hb ha ((Radial.Band G Δ a)ᗮ.sub_mem hx hy) k j
    rw [(polarize hc hb x y a j k).1] at hm
    rw [(polarize hc hb x y a j k).2] at hn
    rw [variation,abs_le]
    constructor <;> linarith only [hm,hn]
  | succ n ih =>
    rw [variation]
    exact (add_le_add (ih _ _) (ih _ _)).trans_eq (by rw [Moment.next,Moment.next]; ring)

theorem bounded (ha : 0 ≤ a) (hx : x ∈ (Radial.Band G Δ a)ᗮ)
    (hy : y ∈ (Radial.Band G Δ a)ᗮ) :
    Moment.Bounded (sample a x y) ((‖x‖^2 + ‖y‖^2)/2) := by
  intro n
  refine (branch hc hb ha hx hy n 0 0).trans_eq ?_
  simp [step,sample,tick,Moment.weight,flow_one hc hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
