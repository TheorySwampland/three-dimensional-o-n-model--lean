module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Remote.Depth
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An inner and an outer reading in the same real radial space.
Use the full positive vectors at both ends and the spectral gap on
the central part after removing the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open scoped RealInnerProductSpace
namespace Decorrelation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {v u w : E} {C q θ a b z : ℝ} {n : ℕ}

/-- Bounds on a true positive reading before the vacuum is subtracted. -/
structure End (T : E →L[ℝ] E) (v u : E) (C q a : ℝ) : Prop where
  mass : ⟪u,v⟫ = a
  pos : 0 ≤ a
  unit : ‖u‖ ≤ 1
  damp : ∀ m : ℕ, ‖(T^m) u‖ ≤ C*(a+q^m*‖u‖)

structure Axis (T : E →L[ℝ] E) (v : E) (θ : ℝ) : Prop where
  vacuum : T v = v
  norm : ‖v‖ = 1
  flip : ∀ x y, ⟪T x,y⟫ = ⟪x,T y⟫
  gap : ∀ x, ⟪x,v⟫ = 0 → ∀ m : ℕ, ‖(T^m) x‖ ≤ θ^m*‖x‖

theorem Axis.fixed (h : Axis T v θ) (m : ℕ) : (T^m) v = v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change T ((T^m) v) = v
    rw [ih,h.vacuum]

theorem Axis.move (h : Axis T v θ) (m : ℕ) (x y : E) : ⟪(T^m) x,y⟫ = ⟪x,(T^m) y⟫ := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change ⟪T ((T^m) x),y⟫ = _
    rw [h.flip,ih,← pow_succ',pow_succ]
    rfl

theorem End.center (e : End T v u C q a) (h : Axis T v θ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (m : ℕ) : ‖(T^m) (u - a • v)‖ ≤ (C+1)*(a+q^m) := by
  rw [map_sub,map_smul,h.fixed]
  have he := e.damp m
  have hh := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl a) (mul_le_of_le_one_right (pow_nonneg hq m) e.unit)) hC
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg e.pos,h.norm]
  linarith only [he.trans hh,pow_nonneg hq m]

theorem pair_estimate (h : Axis T v θ) (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hq : 0 ≤ q)
    (hu : End T v u C q a) (hw : End T v w C q b) (hz : ⟪(T^n) u,w⟫ = z) :
    Bound ((C+1)^2) q θ a b z n := by
  intro m hm
  let x := u - a • v
  let y := w - b • v
  have hx : ⟪x,v⟫ = 0 := by
    rw [show x = u - a • v from rfl,inner_sub_left,real_inner_smul_left,
      hu.mass,real_inner_self_eq_norm_sq,h.norm]
    ring
  have hy : ⟪(T^m) x,v⟫ = 0 := by rw [h.move,h.fixed,hx]
  have hz' : ⟪(T^n) x,y⟫ = z-a*b := by
    change ⟪(T^n) x,w-b • v⟫ = _
    rw [inner_sub_right,real_inner_smul_right,h.move n x v,h.fixed,hx,
      show x = u - a • v from rfl,map_sub,map_smul,h.fixed,inner_sub_left,
      real_inner_smul_left,real_inner_comm w v,hw.mass,hz]
    ring

  have he : ⟪(T^n) x,y⟫ = ⟪(T^(n-(m+m))) ((T^m) x),(T^m) y⟫ := by
    rw [← h.move]
    conv_lhs => rw [show n = m + ((n-(m+m)) + m) by omega,pow_add,pow_add]
    rfl
  rw [← hz',he]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  have hx' := (h.gap _ hy (n-(m+m))).trans
    (mul_le_mul_of_nonneg_left (hu.center h hC hq m) (pow_nonneg hθ _))
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul hx' (hw.center h hC hq m)
    (norm_nonneg _) ((norm_nonneg _).trans hx')).trans ?_)
  exact le_of_eq (by ring)

end Decorrelation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
