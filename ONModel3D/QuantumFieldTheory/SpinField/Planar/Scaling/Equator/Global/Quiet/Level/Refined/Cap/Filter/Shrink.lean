module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Contraction
import Mathlib.Tactic.Linarith

/-! The heat of one unit of time intertwines the quarter disk
vector with radial contraction. Injectivity removes the heat from
both sides after an ordinary dilation of the operator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (expect Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion conjugate mem_conjugate)
open Thermal.Dose.Transport.Physical
open Real (exp log)
open Set
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω x y z : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {K m : H →L[ℂ] H} {r d : ℝ}

open Thermal.Dose.Transport.Physical.Quarter (Reading)
variable {A : VonNeumannAlgebra H}

omit [CompleteSpace H] in
theorem transfer (h : Heats J l p) (hr : r ∈ Ioc (0:ℝ) 1)
    {a b : H} (hx : p 1 x = l (log 2) (J.push (p 1) a))
    (hy : p 1 y = l (log 2) (J.push (p 1) b))
    (he : y = l (log r) x) : b = radial J l p r a := by
  have hp : p 1 y = l (log 2) (J.push (p 1) (radial J l p r a)) := by
    have he₁ := h.add (1-r) r (sub_nonneg.mpr hr.2) hr.1.le y
    rw [sub_add_cancel] at he₁
    have he₂ := h.scale (log r) 1 zero_le_one x
    rw [Real.exp_log hr.1,mul_one] at he₂
    have he₃ := h.propagate hr (one_pos : 0 < (1:ℝ)) a
    rw [one_mul,mul_one,mul_one] at he₃
    rw [he₁,he,← he₂,hx,Heats.dilate_add,← Real.log_mul hr.1.ne' two_ne_zero,mul_comm r]
    exact he₃
  have hi := (l _).injective (hy.symm.trans hp)
  rw [J.push_apply,J.push_apply] at hi
  refine J.act.injective (sub_eq_zero.mp (h.heat_injective zero_le_one ?_))
  rw [map_sub]
  exact sub_eq_zero.mpr (J.act.injective hi)

theorem shrink (h : Heats J l p) (q : Reading A Ω J l p)
    (hr : r ∈ Ioc (0:ℝ) 1) (X Y : Row.self A)
    (he : Y.val Ω = l (log r) (X.val Ω)) :
    Row.quarter q.disk.1 q.disk.2 Y =
      radial J l p r (Row.quarter q.disk.1 q.disk.2 X) := by
  rw [quarter_eq,quarter_eq]
  exact transfer h hr (q.time _ X.property.1) (q.time _ Y.property.1) he

theorem into (S : Stage M D P Ω J C l p) (hr : r ∈ Ioc (0:ℝ) 1)
    {X : H →L[ℂ] H} (hx : X ∈ M (disc 1)) :
    (l (log r)).conjStarAlgEquiv X ∈ M (disc 1) := by
  have hy : (l (log r)).conjStarAlgEquiv X ∈ conjugate (l (log r)) (M (disc 1)) :=
    mem_conjugate.mpr (by rw [StarAlgEquiv.symm_apply_apply]; exact hx)
  rw [S.dilate _ _ one_pos,Real.exp_log hr.1,mul_one] at hy
  exact S.round.mono r 1 hr.1 hr.2 hy

theorem rescale (S : Stage M D P Ω J C l p)
    (q : Reading (M (disc 1)) Ω J l p) (hr : r ∈ Ioc (0:ℝ) 1) (X : Row.self (M (disc 1))) :
    ∃ Y : Row.self (M (disc 1)), ‖Y‖ ≤ ‖X‖ ∧
      Row.quarter q.disk.1 q.disk.2 Y =
        radial J l p r (Row.quarter q.disk.1 q.disk.2 X) := by
  let U := l (log r)
  let Y : Row.self (M (disc 1)) :=
    ⟨_,into S hr X.property.1,by rw [← map_star,X.property.2]⟩
  refine ⟨Y,?_,shrink S.heats q hr X Y ?_⟩
  · change ‖U.conjStarAlgEquiv X.val‖ ≤ ‖X.val‖
    refine (U.conjStarAlgEquiv X.val).opNorm_le_bound (norm_nonneg _) fun x => ?_
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,U.norm_map]
    exact (X.val.le_opNorm _).trans_eq (by rw [U.symm.norm_map])
  change U.conjStarAlgEquiv X.val Ω = U (X.val Ω)
  unfold U
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,flow_symm,S.fixed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Filtered
end
