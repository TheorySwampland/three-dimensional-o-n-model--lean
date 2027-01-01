module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Mesh.Bill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact central derivative of a quadratic conformal field is the
sum of its dilation and a skew matrix, at every lattice site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Selection.Observation.Estimate.Discrete (diff vector tensor)
open Rigid.Special.WallFilter (grad)
open Rigid.Special.WallFilter.Lattice (pair pair_sum diff_support)
open QFTInfra.LatticeMaximalCorrelation (shift_sum shift_smul)
variable {n : ℕ} {σ : SpinConfiguration 2}

def skew (a : Velocity) (x : Point 2) (i j : Fin 3) :=
  (if a.i = i then a.turn x j else 0) - (if a.i = j then a.turn x i else 0)

theorem skew_swap (a : Velocity) (x : Point 2) (i j : Fin 3) :
    skew a x i j = -skew a x j i := by rw [skew,skew,neg_sub]

theorem off_increment (a : Velocity) (x : Point 2) (h : i ≠ j) (t : ℝ) :
    a.value (x+t • Pi.single i 1) j = a.value x j + skew a x i j * t -
      (if a.i = j then a.bend else 0) * t^2 := by
  have hs : ∑ k, (x k+(t • Pi.single i 1 : Point 2) k)^2 =
      (∑ k, x k^2) + 2*x i*t + t^2 := by
    rw [Velocity.square x (t • Pi.single i 1)]
    simp [Pi.single_apply,ite_pow]
  simp only [Velocity.value,Velocity.quadratic,Pi.add_apply,hs,skew,Velocity.turn]
  by_cases hi : a.i = i
  · simp [hi,h,Ne.symm h]
    ring
  by_cases hj : a.i = j
  · simp [hj,Ne.symm h]
    ring
  simp [hi,hj,Ne.symm h]

theorem diff_speed (F : Frame) (a : Velocity) (i j : Fin 3) (w : Site) :
    diff (spacing F.t) i (speedAt F a j) w =
      (if i = j then a.weight (F.position w) else 0) + skew a (F.position w) i j := by
  have hh : 0 < (spacing F.t).val := (spacing F.t).property
  obtain ⟨hp,hm⟩ := Rigid.Special.WallFilter.Lattice.position_step (spacing F.t) w i
  simp only [diff,speedAt,Frame.position_eq,hp,hm,sub_eq_add_neg (Stress.position _ w),← neg_smul]
  by_cases he : i = j
  · subst j
    rw [increment,increment,skew,sub_self,ite_eq_left rfl,add_zero]
    field_simp
    ring
  rw [off_increment a _ he,off_increment a _ he,ite_eq_right he,zero_add]
  field_simp
  ring

theorem tensor_symmetric (F : Frame) (hs : ∀ σ, (U σ).IsSymm) (i j : Fin 3) :
    tensorAt F U i j = tensorAt F U j i := by
  funext σ
  simp only [tensorAt,Count.corrected,tensor,Pi.add_apply,Pi.smul_apply,eq_comm (a := i) (b := j),
    (hs σ).apply i j]

theorem contract (F : Frame) (a : Velocity) (ht : ∀ σ, (U σ).trace = 0)
    (hs : ∀ σ, (U σ).IsSymm) (w : Site) :
    ∑ j, ∑ i, diff (spacing F.t) i (speedAt F a j) w • tensorAt F U i j =
      a.weight (F.position w) • F.A := by
  let d (i j : Fin 3) := skew a (F.position w) i j • tensorAt F U i j
  have he : ∑ j, ∑ i, d i j = -(∑ j, ∑ i, d i j) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold d
    rw [skew_swap,tensor_symmetric F hs i j,neg_smul]
  have hz : ∑ j, ∑ i, d i j = 0 := by
    funext σ
    have ha := congrFun he σ
    rw [Pi.neg_apply] at ha
    rw [Pi.zero_apply]
    linarith only [ha]
  simp only [diff_speed,add_smul,Finset.sum_add_distrib]
  rw [hz,add_zero]
  have hh (j : Fin 3) : ∑ i, (if i = j then a.weight (F.position w) else 0) •
      tensorAt F U i j = a.weight (F.position w) • tensorAt F U j j := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _),ite_eq_left rfl]
    intro i _ hi
    rw [ite_eq_right hi,zero_smul]
  simp only [hh,← Finset.smul_sum]
  rw [show ∑ j, tensorAt F U j j = F.A from Count.corrected_trace _ ht F.A]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
