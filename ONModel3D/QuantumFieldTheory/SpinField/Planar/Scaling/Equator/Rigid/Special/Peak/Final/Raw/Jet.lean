module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Axis.Operator.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Record the successive partial derivatives, in the order of
integration used by the three coordinate ramp identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open QFTInfra.Foundation (Point)
open Set Metric
open scoped ContDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : Point 2 → X →L[ℝ] ℝ} {x : Point 2}

def directions : (n : ℕ) → Fin n → Point 2
  | 0 => Fin.elim0
  | n+1 => Fin.cons (Pi.single ⟨min 2 (n/2),by omega⟩ (1:ℝ)) (directions n)

theorem directions_one (n : ℕ) (i : Fin n) : ‖directions n i‖ = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => simp [directions,Pi.norm_single]
    | succ j => simp [directions,ih]

theorem directions_step (n : Fin 6) :
    directions n.succ.val = Fin.cons (Pi.single (Axis.direction n) (1:ℝ)) (directions n.val) := by
  have hh : min 2 (n.val/2) = n.val/2 := by omega
  change directions (n.val+1) = _
  rw [directions]
  have he : (⟨min 2 (n.val/2),by omega⟩ : Fin 3) = Axis.direction n := Fin.ext hh
  rw [he]

def jet (R : Point 2 → X →L[ℝ] ℝ) (n : Fin 7) (x : Point 2) :=
  iteratedFDeriv ℝ n.val R x (directions n.val)

theorem jet_zero (R : Point 2 → X →L[ℝ] ℝ) (x : Point 2) : jet R 0 x = R x :=
  rfl

theorem jet_apply (h : ContDiff ℝ ∞ R) (n : Fin 7) (x : Point 2) (g : X) :
    jet R n x g = iteratedFDeriv ℝ n.val (fun x => R x g) x (directions n.val) := by
  let ev := ContinuousLinearMap.apply ℝ ℝ g
  have he := ev.iteratedFDeriv_comp_left (x := x) h.contDiffAt
    (i := n.val) (by simp)
  exact (congrArg (fun T => T (directions n.val)) he).symm

theorem jet_derivative (h : ContDiff ℝ ∞ R) (n : Fin 6) (x : Point 2) (g : X) :
    HasDerivAt (fun t => jet R n.castSucc (Axis.line x (Axis.direction n) t) g)
      (jet R n.succ x g) 0 := by
  simp only [jet_apply h,Fin.val_castSucc]
  have hc : ContDiff ℝ ∞ (fun x => R x g) := (ContinuousLinearMap.apply ℝ ℝ g).contDiff.comp h
  have hd := hc.differentiable_iteratedFDeriv (m := n.val) (by exact WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) x
  have hl : HasDerivAt (Axis.line x (Axis.direction n)) (Pi.single (Axis.direction n) (1:ℝ)) 0 := by
    unfold Axis.line
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const
      (Pi.single (Axis.direction n) (1:ℝ) : Point 2)).const_add x
  rw [directions_step]
  change HasDerivAt _ (iteratedFDeriv ℝ (n.val+1) (fun x => R x g) x (Fin.cons (Pi.single (Axis.direction n) (1:ℝ)) (directions n.val))) (0:ℝ)
  rw [hd.iteratedFDeriv_succ_apply_left',
    Fin.cons_zero,Fin.tail_cons]
  exact (hd.continuousMultilinear_apply_const _).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp [Axis.line])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
