module

public import UniqueCFT.Conformal.Spectrum.Unique
public import UniqueCFT.Conformal.Domain.Tube
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! A unitary group with a contractive continuation to the upper half-plane
has a heat semigroup. Only the continued operators and their real boundary
values enter, so any future translation of a physical vacuum can be used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain Complex Set Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : TubeAxis E} {U : OneParameterUnitaryGroup E}

/-- The real boundary values of the continuation form the given group. -/
def Continues (A : TubeAxis E) (U : OneParameterUnitaryGroup E) : Prop :=
  ∀ t : ℝ, A.act t = U.U t

namespace Continues

variable (h : Continues A U)

include h

theorem zero (x : E) : A.act 0 x = x := by
  have he := DFunLike.congr_fun (h 0) x
  simpa only [ofReal_zero, U.zero, one_apply_eq_self] using he

theorem add_real {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (x : E) :
    A.act (z+t) x = A.act z (U.U t x) := by
  refine ((A.upper x).shift (show 0 ≤ (t : ℂ).im by simp)).unique
    (((A.upper (U.U t x)).mono (norm_orbit U t x).le)) (fun r => ?_) hz
  rw [← ofReal_add, h, h, U.add, ContinuousLinearMap.comp_apply]

theorem commute {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) (x : E) :
    A.act z (U.U t x) = U.U t (A.act z x) := by
  refine (A.upper (U.U t x)).unique
    ((A.upper x).map (U.U t) (fun x => (norm_orbit U t x).le)) (fun r => ?_) hz
  rw [h, ← ContinuousLinearMap.comp_apply, ← U.add,
    ← ContinuousLinearMap.comp_apply, ← U.add, add_comm]

theorem add {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im) (x : E) :
    A.act (z+w) x = A.act z (A.act w x) := by
  refine ((A.upper x).shift hw).unique (A.upper (A.act w x)) (fun t => ?_) hz
  rw [add_comm, h.add_real hw, h.commute hw, h]

theorem fixed {x : E} (hv : ∀ t : ℝ, U.U t x = x) {z : ℂ} (hz : 0 ≤ z.im) :
    A.act z x = x := by
  have hx : UpperBound (fun _ : ℂ => x) ‖x‖ :=
    ⟨differentiableOn_const _, continuousOn_const, fun _ _ => le_rfl⟩
  exact (A.upper x).unique hx (fun t => (DFunLike.congr_fun (h t) x).trans (hv t)) hz

private theorem derivative {x : E} (hx : x ∈ U.generatorDomain) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w => A.act w x) (I • A.act z (energy U x)) z := by
  let F := fun w => A.act w x
  have hd : HasDerivAt F (deriv F z) z :=
    ((A.upper x).hol.differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hz)).hasDerivAt
  have hs : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
    simpa using (ofRealCLM.hasDerivAt (x := 0)).const_add z
  have h₁ : HasDerivAt (fun t : ℝ => F (z + t)) (deriv F z) 0 := by
    have hh : HasDerivAt F (deriv F z) (z + ((0 : ℝ) : ℂ)) := by simpa using hd
    simpa only [Function.comp_def, one_smul] using hh.scomp (h := fun t : ℝ => z + (t : ℂ)) 0 hs
  have h₂ := (A.act z).hasFDerivAt.restrictScalars ℝ |>.comp_hasDerivAt 0
    (hasDerivAt_energy U hx)
  change HasDerivAt (fun t => A.act z (U.U t x)) (A.act z (I • energy U x)) 0 at h₂
  rw [map_smul] at h₂
  have he : deriv F z = I • A.act z (energy U x) := by
    simp only [F, h.add_real hz.le] at h₁
    exact h₁.unique h₂
  rwa [he] at hd

omit h [CompleteSpace E] in
theorem vertical_cont (A : TubeAxis E) (x : E) :
    ContinuousOn (fun t => A.act (vertical t) x) (Ici 0) :=
  (A.upper x).cont.comp (continuous_ofReal.mul continuous_const).continuousOn
    (fun _ ht => by simpa using ht)

private theorem vertical_derivative {x : E} (hx : x ∈ U.generatorDomain) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => A.act (vertical s) x) (-(A.act (vertical t) (energy U x))) t := by
  have hv : HasDerivAt vertical I t := by
    simpa [vertical] using! (ofRealCLM.hasDerivAt (x := t)).mul_const I
  have hz : 0 < (vertical t).im := by simpa using ht
  simpa only [Function.comp_def, smul_smul, I_mul_I, neg_smul, one_smul] using
    (h.derivative hx hz).scomp t hv

theorem vertical_within {x : E} (hx : x ∈ U.generatorDomain)
    (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s => A.act (vertical s) x)
      (-(A.act (vertical t) (energy U x))) (Ici 0) t := by
  rcases (show 0 ≤ t from ht).eq_or_lt with he | he
  · subst t
    have hv (y : E) : ContinuousWithinAt (fun s => A.act (vertical s) y) (Ioi 0) 0 :=
      (vertical_cont A y 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
    apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0)
      (fun s hs => (h.vertical_derivative hx hs).differentiableAt.differentiableWithinAt)
      (hv x) self_mem_nhdsWithin
    refine ((hv (energy U x)).tendsto.neg).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h.vertical_derivative hx hs).deriv.symm
  · exact (h.vertical_derivative hx he).hasDerivWithinAt

/-- The contraction semigroup in imaginary time. -/
def heat : Heat U where
  T t := (A.act (vertical t)).restrictScalars ℝ
  zero x := by
    change A.act (vertical 0) x = x
    simpa [vertical] using h.zero x
  add s t hs ht x := by
    change A.act (vertical (s+t)) x = A.act (vertical s) (A.act (vertical t) x)
    rw [show vertical (s+t) = vertical s + vertical t by simp [vertical, add_mul]]
    exact h.add (by simpa using hs) (by simpa using ht) x
  contract t ht x := A.contract (by simpa using ht) x
  commute t ht s x := h.commute (z := vertical t) (by simpa using ht) s x
  derivative x hx t ht := h.vertical_within hx t ht

theorem heat_apply (t : ℝ) (x : E) : h.heat.T t x = A.act (vertical t) x := rfl

theorem heat_tendsto (x : E) : Tendsto (fun u => h.heat.T u x) (𝓝[>] 0) (𝓝 x) := by
  have ht : ContinuousWithinAt (fun s => A.act (vertical s) x) (Ioi 0) 0 :=
    (vertical_cont A x 0 (mem_Ici.mpr le_rfl)).mono Ioi_subset_Ici_self
  have hh := ht.tendsto
  rwa [show A.act (vertical 0) x = x from h.heat.zero x] at hh

end Continues

/-- Reflection of a bounded function on the upper half-plane. -/
private theorem reflected {F : ℂ → ℂ} {B : ℝ} (hF : UpperBound F B) :
    UpperBound (fun z => conj (F (-conj z))) B := by
  constructor
  · intro z hz
    have hn : -conj z ∈ {w : ℂ | 0 < w.im} := by
      simpa only [mem_ofPred_eq, neg_im, conj_im, neg_neg] using hz
    have hd := hF.hol.differentiableAt
      ((isOpen_lt continuous_const continuous_im).mem_nhds hn)
    have hd' : DifferentiableAt ℂ (fun w => F (-w)) (conj z) :=
      hd.comp (conj z) differentiableAt_id.neg
    simpa only [Function.comp_def, conj_conj] using hd'.conj_conj.differentiableWithinAt
      (s := {w : ℂ | 0 < w.im})
  · exact continuous_star.comp_continuousOn
      (hF.cont.comp (continuous_star.neg.continuousOn)
        (fun z hz => by simpa only [mem_ofPred_eq, neg_im, star_def, conj_im, neg_neg] using hz))
  · intro z hz
    rw [norm_conj]
    exact hF.bound _ (by simpa using hz)

omit [CompleteSpace E] in
private theorem upper_inner (A : TubeAxis E) (x y : E) :
    UpperBound (fun z => ⟪x, A.act z y⟫_ℂ) (‖x‖ * ‖y‖) where
  hol := (innerSL ℂ x).differentiable.comp_differentiableOn (A.upper y).hol
  cont := (innerSL ℂ x).continuous.comp_continuousOn (A.upper y).cont
  bound _ hz := (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (A.contract hz y) (norm_nonneg _))

/-- Imaginary times act symmetrically. -/
theorem Continues.symmetric (h : Continues A U) {s : ℝ} (hs : 0 ≤ s) (x y : E) :
    ⟪x, A.act (vertical s) y⟫_ℂ = ⟪A.act (vertical s) x, y⟫_ℂ := by
  have hi (t : ℝ) (x y : E) : ⟪U.U t x, U.U t y⟫_ℂ = ⟪x,y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
      U.unitary_left, one_apply_eq_self]
  have he (t : ℝ) : ⟪x, A.act t y⟫_ℂ = conj ⟪y, A.act (-conj (t : ℂ)) x⟫_ℂ := by
    rw [conj_ofReal, ← ofReal_neg, h, h, inner_conj_symm]
    conv_rhs => rw [← hi t]
    rw [← ContinuousLinearMap.comp_apply, ← U.add, add_neg_cancel, U.zero, one_apply_eq_self]
  have hz : 0 ≤ (vertical s).im := by simpa using hs
  have hr := (upper_inner A x y).unique (reflected (upper_inner A y x)) he hz
  rwa [inner_conj_symm, show -conj (vertical s) = vertical s by simp [vertical]] at hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
