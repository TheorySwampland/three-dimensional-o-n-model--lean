module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Form
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compensation for the normal component of the flux

The only geometric symmetry used is the adjoint for the plane at
distance r/2. Differentiation of the real weight cancels its translation
term for a pair of primaries of equal energy.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action.Heat

open Filter
open scoped Topology

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {H : ℝ → Form W} {L : Module.End ℝ W}
    {d p r : ℝ} {x y : W}

theorem primary (h : A.Heat H L) (hp : A.Primary d x) : A.Primary d (L x) :=
  ⟨by rw [h.commuteD,hp.eigen,map_smul],fun i => by rw [h.commuteK,hp.kill,map_zero]⟩

theorem ward (h : A.Heat H L) (hr : 0 < r) (hp : A.Primary d x) (hq : A.Primary d y) :
    H r (A.P 2 x) y = -(2*d/r) * H r x y := by
  have hw := h.normal r hr x y
  rw [hp.kill,hq.kill,hq.eigen,map_zero,LinearMap.zero_apply,zero_add,
    map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at hw
  rw [h.translate r hr]
  field_simp
  apply mul_left_cancel₀ hr.ne'
  linarith only [hw]

theorem derivative_pair (h : A.Heat H L) (hr : 0 < r)
    (hp : A.Primary d x) (hq : A.Primary d y) :
    HasDerivAt (fun t => H t x y) (H r (L x) y - (2*d/r) * H r x y) r := by
  have he := h.derivative r hr x y
  rw [map_add,LinearMap.add_apply,h.ward hr hp hq,neg_mul,add_comm,← sub_eq_add_neg] at he
  exact he

theorem derivative_weight (h : A.Heat H L) (hr : 0 < r)
    (hp : A.Primary d x) (hq : A.Primary d y) :
    HasDerivAt (fun t => t^(2*d) * H t x y) (r^(2*d) * H r (L x) y) r := by
  have hw := (Real.hasDerivAt_rpow_const (p := 2*d) (Or.inl hr.ne')).mul
    (h.derivative_pair hr hp hq)
  convert hw using 1
  rw [Real.rpow_sub hr,Real.rpow_one]
  field_simp
  ring

def slope (H : ℝ → Form W) (L : Module.End ℝ W) (x : W) (r : ℝ) : ℝ :=
  H r (L x) x / H r x x

theorem derivative_slope (h : A.Heat H L) (hr : 0 < r)
    (hp : A.Primary d x) (hx : x ≠ 0) :
    HasDerivAt (slope H L x) ((H r (L x) (L x) * H r x x - H r (L x) x ^ 2) /
      H r x x ^ 2) r := by
  have hw := (h.derivative_pair hr (h.primary hp) hp).div
    (h.derivative_pair hr hp hp) ((h.positive r hr).pos x hx).ne'
  convert hw using 1
  · rfl
  rw [h.residual r hr (L x) x]
  ring


end Action.Heat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
