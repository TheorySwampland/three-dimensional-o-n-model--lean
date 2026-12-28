module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Differentiate
import Mathlib.Tactic

/-! Single-site rotations on the visible and tilted hidden coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset
open FixedCenter.Large.Sign (flip unit)
open Sign (axis action interaction)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h : ℝ} {p : Site →+ T} {c : Fin N}

open LayerBridge.Capacity (Changes turn)
open FixedCenter.Large.Projection (ev)
variable {i j : T} {X Y U V : (T → Spin N) → (T → ℤˣ) → ℝ}

open LayerBridge.Capacity (changes_projection changes_transverse)
open LeeYang (projection)
open PhaseDiagram.Length (pole_apply inner_pole)

def diag (i j : T) : ℝ := if j = i then 1 else 0

omit [AddCommGroup T] [Fintype T] in
theorem diag_self (i : T) : diag i i = 1 := by simp [diag]

omit [AddCommGroup T] [Fintype T] in
theorem diag_le (i j : T) : 0 ≤ diag i j :=
  ite_nonneg zero_le_one le_rfl

omit [AddCommGroup T] in
theorem sum_diag (i : T) : ∑ j, diag i j = 1 := by simp [diag]

omit [AddCommGroup T] [Fintype T] in
theorem changes_coord (hc : c ≠ 0) (i j : T) :
    Changes 0 c (Pi.single i 1) (fun σ => (σ j).val c) (fun σ => diag i j * axis σ j) := by
  intro t σ
  refine (LayerBridge.Capacity.hasDerivAt_turn_coord 0 c c (Pi.single i 1) t σ j).congr_deriv ?_
  simp [LayerBridge.Capacity.generator, PhaseDiagram.Infrared.planeGenerator_apply, inner_pole,
    pole_apply, hc,axis,diag,Pi.single_apply]

omit [AddCommGroup T] [Fintype T] in
theorem changes_axis (hc : c ≠ 0) (i j : T) :
    Changes 0 c (Pi.single i 1) (fun σ => axis σ j) (fun σ => -(diag i j * (σ j).val c)) := by
  intro t σ
  refine (LayerBridge.Capacity.hasDerivAt_turn_coord 0 c 0 (Pi.single i 1) t σ j).congr_deriv ?_
  simp [LayerBridge.Capacity.generator, PhaseDiagram.Infrared.planeGenerator_apply, inner_pole,
    pole_apply,hc.symm,diag,Pi.single_apply]

omit [AddCommGroup T] in
theorem changes_total (hc : c ≠ 0) (i : T) (ε : T → ℤˣ) :
    Changes 0 c (Pi.single i 1) (fun σ => total σ ε) (fun σ => -(bit i ε * (σ i).val c)) := by
  have hd := changes_transverse hc.symm (Pi.single i 1) (fun j => bit j ε)
  simp only [projection, Pi.single_apply, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_univ,
    ite_true] at hd
  exact hd

omit [AddCommGroup T] in
theorem changes_along (hc : c ≠ 0) (i : T) :
    Changes 0 c (Pi.single i 1) (along c) (fun σ => axis σ i) := by
  intro t σ
  simpa only [projection, Pi.single_apply, ite_mul, zero_mul, mul_one, one_mul, sum_ite_eq',
    mem_univ, ite_true, along, axis] using
    changes_projection hc.symm (Pi.single i 1) (fun _ => 1) t σ

theorem changes_source (hc : c ≠ 0) (β : ℝ) (p : Site →+ T) (h : ℝ) (i j : T) (ε : T → ℤˣ) :
    Changes 0 c (Pi.single i 1) (fun σ => source β p h j σ ε)
      (fun σ => -(edge β p j i * (bit i ε * (σ i).val c))) := by
  intro t σ
  have hd := changes_transverse hc.symm (Pi.single i 1)
    (fun k => edge β p j k * bit k ε) t σ
  simpa only [source, val, axis, projection, Pi.single_apply, ite_mul, zero_mul, one_mul,
    sum_ite_eq', mem_univ, ite_true, mul_assoc] using hd.const_add h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
