module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Low.Line
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Linarith

/-! Compare all mixed spatial derivatives along the same scalar
curvature segment by one further derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Source.Motion
open Source.Gate (width_pos)
open scoped Topology

variable {s t u h R q r L ℓ C K ε a : ℝ} {x : Point 2} {m : ℕ}

open scoped ContDiff
open Source.Gate (safe safe_pos safe_eq)
namespace Model

variable {v z : Point 2} {A : ℝ}

variable {f : Directions → ℝ} {j : ℕ} {p : ℝ}

def frozen (f : Directions → ℝ) (p : ℝ) (x : Point 2) := f (x,p)

theorem derivative (hf : ContDiff ℝ ∞ f) (p : ℝ) (V : Fin j → Point 2) :
    iteratedFDeriv ℝ j (frozen f p) 0 V =
      iteratedFDeriv ℝ j f (0,p) (fun i => (V i,0)) := by
  let L := ContinuousLinearMap.inl ℝ (Point 2) ℝ
  have he : frozen f p = fun x => f ((0,p)+L x) := by funext x; simp [frozen,L]
  rw [he,affine hf L,map_zero,add_zero]
  rfl

theorem step (hf : ContDiff ℝ ∞ f) (V : Fin j → Directions) (p : ℝ) :
    HasDerivAt (fun z : ℝ => iteratedFDeriv ℝ j f (0,z) V)
      (iteratedFDeriv ℝ (j+1) f (0,p) (Fin.cons ((0,1) : Directions) V)) p := by
  have hd := hf.differentiable_iteratedFDeriv (m := j)
    (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top _)) ((0,p) : Directions)
  have hh : HasDerivAt (fun z : ℝ => ((0,z) : Directions)) (0,1) p :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' p)
  rw [hd.iteratedFDeriv_succ_apply_left',Fin.cons_zero,Fin.tail_cons]
  exact (hd.continuousMultilinear_apply_const V).hasFDerivAt.comp_hasDerivAt p hh

theorem compare (hf : ContDiff ℝ ∞ f) (hp : p ≤ 0)
    (V : Fin j → Point 2) (hv : ∀ i, ‖V i‖ ≤ 1)
    (hb : ∀ z ∈ Icc p 0, ∀ W : Fin (j+1) → Directions, (∀ i, ‖W i‖ ≤ 1) →
      |iteratedFDeriv ℝ (j+1) f (0,z) W| ≤ C) :
    |iteratedFDeriv ℝ j (frozen f 0) 0 V-iteratedFDeriv ℝ j (frozen f p) 0 V| ≤ C*(-p) := by
  let W := fun i => ((V i,0) : Directions)
  have hw : ∀ i, ‖(Fin.cons ((0,1) : Directions) W : Fin (j+1) → Directions) i‖ ≤ 1 := by
    intro i
    cases i using Fin.cases with
    | zero => simp [Prod.norm_def]
    | succ i => simp [W,Prod.norm_def,hv i]
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := p) (b := 0) (fun z _ => (step hf W z).hasDerivWithinAt)
    (fun z hz => (Real.norm_eq_abs _).trans_le (hb z (Ico_subset_Icc_self hz) _ hw)) 0
      (right_mem_Icc.mpr hp)
  rw [derivative hf,derivative hf]
  rw [Real.norm_eq_abs,zero_sub] at h
  exact h

end Model
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Low
end
