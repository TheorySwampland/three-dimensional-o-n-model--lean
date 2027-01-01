module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Both the scalar and tensor estimates are read on the same absolute wall at adjacent clocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open Selection.Observation.Estimate.Discrete (Raw tensor vector vector_sub)
open WallFilter (grad_sub)
open WallFilter.Lattice (pair_sub)
open Equator.Quiet.Profile.Insertion (Entries Edge)
variable {U V : Raw} {M K H : ℝ}

open Peak.Wall (terminal)
open Selection.Observation.Estimate.Discrete.Change.Coarse (trajectory)
open Stress.Fixed.Construction.Mesh
open WallFilter.Linear
open scoped Topology
variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

def inside (t u : ℝ) := log (u/64) + (t+1)

def probe (t u : ℝ) := log (4*u) + (t+1)

theorem inner_eq (t : ℝ) (hu : 0 < u) :
    exp (inside t u) = u/64*exp (t+1) := by
  rw [inside,exp_add,exp_log (by positivity)]

theorem inside_le (t : ℝ) (hd : 4096 ≤ d) (hu : 0 < u) (hh : |log u| ≤ d/64) :
    |inside t u - t| ≤ d/16 ∧ |probe t u - t| ≤ d/2 ∧ |probe t u - (t+1)| ≤ d/2 := by
  have h₁ := log_nonneg (by norm_num : (1:ℝ) ≤ 64)
  have h₂ := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have h₃ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 64)
  have h₄ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  rw [inside,probe,log_div hu.ne' (by norm_num),log_mul (by norm_num : (4:ℝ) ≠ 0) hu.ne']
  simp only [abs_le] at hh ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hh,hd,h₁,h₂,h₃,h₄]

theorem wall_shift (t : ℝ) (s : ℝ) (hd : 0 ≤ d)
    (h : |s-t| ≤ d/16) : exp (t-d)/2 ≤ exp s := by
  refine (div_le_self (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2)).trans
    (exp_le_exp.mpr ?_)
  linarith only [(abs_le.mp h).1,hd]

theorem control_sub {A X : Observable} {s : ℝ} (hd : 0 ≤ d) (hh : |s-t| ≤ d/16)
    (hb : WallFilter.Reading ν (exp (t-d)/2) (X-Primitive.inUnit t (t+1) A))
    (hp : prediction (X-Primitive.inUnit t (t+1) A) ⌊exp s⌋₊ ≤ K*exp (-d)) :
    let U := (exp 1)^3 • X - A
    DependsOn U (box ⌊exp s⌋₊ : Set Site) ∧ prediction U ⌊exp s⌋₊ ≤
      ((exp 1)^3*K)*exp (-d) := by
  intro U
  have he : U = (exp 1)^3 • (X-Primitive.inUnit t (t+1) A) := by
    have hi : (exp 1)^3 * exp (3*(t-(t+1))) = 1 := by
      rw [← exp_natCast_mul,← exp_add]
      norm_num
    rw [Primitive.inUnit,smul_sub,smul_smul,hi,one_smul]
  rw [he,prediction_smul,abs_of_pos (by positivity : 0 < (exp 1)^3),mul_assoc]
  exact ⟨((hb.mono (wall_shift t s hd hh)).smul _).support,
    mul_le_mul_of_nonneg_left hp (by positivity)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
