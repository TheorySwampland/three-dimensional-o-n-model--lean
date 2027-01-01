module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The divergence residual changes with degree four and the scalar count stays fixed. -/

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

open Stress.Fixed.Construction.Displacement (central)
open WallFilter (grad)
open WallFilter.Lattice (pair)

theorem central_scale (c : ℝ) (i : Fin 3) (X : Observable) :
    central i (c • X) = c • central i X := by
  rw [central,central,shift_smul,shift_smul,← smul_sub,smul_comm]

theorem defect (F : Frame) (s : ℝ) (i : Fin 3) :
    (rebase F s).defect i = (exp s)^4 • F.defect i := by
  simp only [Frame.defect,Primitive.defect,rebase,grad,exp_add,Pi.add_apply,Pi.smul_apply,
    central_scale,smul_add,smul_smul]
  congr 2
  ring

theorem flux (F : Frame) (s u : ℝ) :
    (rebase F s).flux (exp (-s)*u) = F.flux u := by
  have h₀ : pair ((rebase F s).extent (exp (-s)*u)) ((rebase F s).clip (exp (-s)*u))
      (rebase F s).A = pair (F.extent u) (F.clip u) F.A := by
    rw [extent]
    refine Finset.sum_congr rfl fun z _ => ?_
    change (rebase F s).clip _ z • shift z ((exp s)^3 • F.A) = _
    rw [clip,shift_smul,smul_smul]
    congr 1
    field_simp
  rw [Frame.flux,Frame.flux,Count.flux,Count.flux,h₀,extent]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
  have hv : Count.dilation (exp (rebase F s).t) i z = exp (-s) * Count.dilation (exp F.t) i z :=
    congrFun (position F s z) i
  dsimp only
  rw [defect,clip,hv,shift_smul,smul_smul]
  congr 1
  rw [exp_neg]
  field_simp

theorem count (F : Frame) (s u : ℝ) :
    (rebase F s).count (exp (-s)*u) = F.count u := by
  rw [Frame.count,flux]
  rfl

theorem correction (h : ψ 0 = ω 0 - s) :
    (rebase F s).correction (exp (-s)*u) 0 ψ = F.correction u 0 ω := by
  rw [Frame.correction,Frame.correction,count,Frame.position_zero,Frame.position_zero,h]
  simp only [rebase,show F.t+s+(ω 0-s) = F.t+ω 0 by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
