module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Family
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A matrix element of the current with a fixed total amount of heat.
Moving the division point of the heat differentiates the time test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {heat : ℝ → H →L[ℂ] H}
    (Φ : Heated U heat J) (hc : Clock U heat)
    (hU : Group U) (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)

include hc in
omit [CompleteSpace H] in
theorem heat_derivative {a : ℝ} (ha : 0 < a) (v : H) :
    HasDerivAt (fun t => heat t v) (-energy U (heat a v)) a := by
  have h : 0 < a-a/2 := by linarith
  have h₁ := hc.derivative (a-a/2) h _ (hc.regular _ (half_pos ha) v)
  rw [← hc.commute _ h _ (hc.regular _ (half_pos ha) v)] at h₁
  have hp (s : ℝ) (hs : a/2 < s) : heat (s-a/2) (heat (a/2) v) = heat s v := by
    have he := DFunLike.congr_fun (hc.add (s-a/2) (a/2) (sub_nonneg.mpr hs.le) (half_pos ha).le) v
    rw [sub_add_cancel] at he
    exact he.symm
  rw [hp a (by linarith)] at h₁
  refine (h₁.comp_sub_const a (a/2)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show a/2 < a by linarith)] with s hs using (hp s hs).symm

/-- The scalar with total heat b and an extra amount e on each side. -/
def bridge (h : J) (u v : H) (b e x : ℝ) : ℂ :=
  ⟪u,Φ.op h (e+x) (e+(b-x)) v⟫_ℂ

variable {e b x : ℝ}

include hsym in
omit [CompleteSpace H] in
theorem split (h : J) (u v : H) (he : 0 < e) (hx : 0 < e/2+x) (hy : 0 < e/2+(b-x)) :
    bridge Φ h u v b e x =
      ⟪heat (e/2+x) u,Φ.op h (e/2) (e/2) (heat (e/2+(b-x)) v)⟫_ℂ := by
  have hr := DFunLike.congr_fun (Φ.right h (half_pos he) (half_pos he) hy.le) v
  rw [show e/2+(b-x)+e/2 = e+(b-x) by ring] at hr
  have hl := DFunLike.congr_fun (Φ.left h (half_pos he) (show 0 < e+(b-x) by linarith) hx.le) v
  rw [show e/2+x+e/2 = e+x by ring] at hl
  rw [hsym _ hx,show Φ.op h (e/2) (e/2) (heat (e/2+(b-x)) v) = _ from hr]
  exact congrArg (inner ℂ u) hl.symm

include hc hU hsym in
omit [CompleteSpace H] in
theorem bridge_derivative (h : J) (u v : H) (he : 0 < e) (hx : x ∈ Icc (0:ℝ) b) :
    HasDerivAt (bridge Φ h u v b e) (Complex.I * bridge Φ (Φ.dot h) u v b e x) x := by
  have hp : 0 < e/2+x := by linarith only [he,hx.1]
  have hq : 0 < e/2+(b-x) := by linarith only [he,hx.2]
  let Y := Φ.op h (e/2) (e/2)
  let L := heat (e/2+x) u
  let M := heat (e/2+(b-x)) v
  have hL : HasDerivAt (fun t => heat (e/2+t) u) (-energy U L) x :=
    (heat_derivative hc hp u).comp_const_add (e/2) x
  have hM : HasDerivAt (fun t => heat (e/2+(b-t)) v) (energy U M) x := by
    have hs : HasDerivAt (fun t => e/2+(b-t)) (-1) x := by
      simpa using ((hasDerivAt_id' x).const_sub b).const_add (e/2)
    have hf := (heat_derivative hc hq v).scomp x hs
    rwa [neg_one_smul,neg_neg] at hf
  have hY : HasDerivAt (fun t => Y (heat (e/2+(b-t)) v)) (Y (energy U M)) x :=
    (Y.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hM
  have hy : Y M ∈ orbit U := by
    have hl := Φ.left h (a := e/4) (b := e/2) (c := e/4) (by linarith) (half_pos he) (by linarith)
    rw [show e/4+e/4=e/2 by ring] at hl
    unfold Y
    rw [← hl]
    exact hc.regular _ (by linarith) _
  refine ((hL.inner ℂ hY).congr_deriv ?_).congr_of_eventuallyEq ?_
  · change ⟪L,Y (energy U M)⟫_ℂ + ⟪-energy U L,Y M⟫_ℂ = _
    rw [inner_neg_left,← energy_symmetric hU.zero (hc.regular _ hp u) hy,
      split Φ hsym _ u v he hp hq]
    unfold Y
    rw [Φ.moving h (half_pos he) (half_pos he) M (hc.regular _ hq v),inner_sub_right,inner_smul_right]
    change ⟪L,_⟫_ℂ + -(⟪L,_⟫_ℂ - Complex.I * ⟪L,_⟫_ℂ) = Complex.I * ⟪L,Φ.op (Φ.dot h) (e/2) (e/2) M⟫_ℂ
    ring
  · filter_upwards [(isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds hp,
      (isOpen_lt continuous_const (continuous_const.add (continuous_const.sub continuous_id))).mem_nhds hq]
      with t ht hs using split Φ hsym h u v he ht hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
