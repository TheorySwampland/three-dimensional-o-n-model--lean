module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Charge.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A reducing multiplier projection of the radial heat reduces each of its individual
triangular factors. The two heat steps can only increase support. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Selection.Threshold (Fiber level)
open MeasureTheory
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {J C : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H} {K m : H →L[ℂ] H}

open Real (log exp)
open Set

namespace Heated

private theorem parameter {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    ∃ s ∈ Ioc (0:ℝ) 1, (1-s)/(1+s) = u ∧ log ((1+s)^2/(4*s)) = -log (1-u^2) := by
  have h₁ : 0 < 1 + u := by linarith [hu.1]
  have h₂ : 0 < 1 - u := sub_pos.mpr hu.2
  let s := (1-u)/(1+u)
  have hs : 0 < s := div_pos h₂ h₁
  have hi : 0 < 1-u^2 := by nlinarith [hu.1,hu.2]
  refine ⟨s,⟨hs, (div_le_one h₁).mpr (by linarith [hu.1])⟩,?_,?_⟩
  · rw [div_eq_iff (by positivity)]
    unfold s
    field_simp
    ring
  · rw [← Real.log_inv]
    congr 1
    unfold s
    field_simp
    ring

variable (S : Stage M D P Ω J C l p) (g : Geometric D J C l)
    (h : Heated M D P C (unitRadial J l p) m) {q : H →L[ℂ] H}
    (hq : q ∈ D) (hp : IsStarProjection q) (hc : Commute q (unitRadial J l p))

include S g h

private theorem no_leak {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) (e : H →L[ℂ] H)
    (he : e ∈ D) (hep : IsStarProjection e) (hec : Commute e (unitRadial J l p))
    (x : H) (hx : x ∈ P) (hz : e x = 0) :
    e (l (-log (1-u^2)) (p u x)) = 0 ∧ e (l (-log (1-u^2)) x) = 0 := by
  obtain ⟨s,hs,hu',ht⟩ := parameter hu
  let t := -log (1-u^2)
  have h₁ : e (radial J l p s x) = 0 := by
    rw [← mul_apply_eq_comp,(h.commute_radial S hec hs).eq,mul_apply_eq_comp,hz,map_zero]
  rw [radial_apply,hu',ht] at h₁
  have h₂ := h.detect he hep (fun _ hy => S.push_keeps g hu.1 hy)
    (fun _ hne => S.heats.strict_push hu.1 hne) (S.scale_keeps g t (S.heat u hu.1 _ hx)) h₁
  refine ⟨h₂,?_⟩
  let e' := (l (-t)).conjStarAlgEquiv e
  have he' (y : H) : e' y = l (-t) (e (l t y)) := by
    rw [show e' = (l (-t)).conjStarAlgEquiv e from rfl,
      LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,flow_symm,neg_neg]
  have h₃ : e' (p u x) = 0 := by rw [he',h₂,map_zero]
  have h₄ := h.detect (g.scale (-t) _ he) (hep.map _) (S.heat u hu.1)
    (fun _ hne => S.heats.strict_heat hu.1 hne) hx h₃
  exact (l (-t)).map_eq_zero_iff.mp ((he' x).symm.trans h₄)

include hq hp hc

private theorem factors {u : ℝ} (hu : u ∈ Ico (0:ℝ) 1) :
    Commute q (shifted l (-log (1-u^2))) ∧ Commute q (p u) := by
  let t := -log (1-u^2)
  have h₁ : Commute q (shifted l t) := h.commute_of_zero hq hp hc fun e he h₁ h₂ x hx hz =>
    (h.no_leak S g hu e he h₁ h₂ x hx hz).2
  have h₂ : Commute q (shifted l t * p u) := h.commute_of_zero hq hp hc fun e he h₁ h₂ x hx hz =>
    (h.no_leak S g hu e he h₁ h₂ x hx hz).1
  refine ⟨h₁,ContinuousLinearMap.ext fun x => (l t).injective ?_⟩
  have h₃ : q (l t (p u x)) = l t (p u (q x)) := DFunLike.congr_fun h₂.eq x
  have h₄ : q (l t (p u x)) = l t (q (p u x)) := DFunLike.congr_fun h₁.eq (p u x)
  exact h₄.symm.trans h₃

/-- The component projection commutes with all dilations. -/
theorem commute_scale (t : ℝ) (x : H) : q (l t x) = l t (q x) := by
  have h₁ (b : ℝ) (hb : 0 ≤ b) (y : H) : q (l b y) = l b (q y) := by
    have hn := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)
    have hu : Real.sqrt (1 - exp (-b)) ∈ Ico (0:ℝ) 1 := by
      refine ⟨Real.sqrt_nonneg _,?_⟩
      rw [Real.sqrt_lt' one_pos,one_pow]
      exact sub_lt_self _ (Real.exp_pos _)
    have he := (h.factors S g hq hp hc hu).1
    rw [Real.sq_sqrt (sub_nonneg.mpr hn),sub_sub_cancel,Real.log_exp,neg_neg] at he
    exact DFunLike.congr_fun he.eq y
  rcases le_total 0 t with ht|ht
  · exact h₁ t ht x
  apply (l (-t)).injective
  rw [← h₁ _ (neg_nonneg.mpr ht),Heats.dilate_add,Heats.dilate_add,neg_add_cancel,l.zero]
  rfl

/-- The component projection commutes with every nonnegative time heat step. -/
theorem commute_heat {a : ℝ} (ha : 0 ≤ a) (x : H) : q (p a x) = p a (q x) := by
  rcases ha.eq_or_lt with rfl|ha
  · rw [S.heats.zero,S.heats.zero]
  let t := log (2*a)
  have h₁ (y : H) : q (p (1/2) y) = p (1/2) (q y) :=
    DFunLike.congr_fun (h.factors S g hq hp hc (show (1/2:ℝ) ∈ Ico (0:ℝ) 1 by constructor <;> norm_num)).2.eq y
  have he (y : H) : l t (p (1/2) y) = p a (l t y) := by
    rw [S.heats.scale _ _ (by norm_num),show exp t * (1/2) = a by
      unfold t
      rw [Real.exp_log (by positivity)]
      ring]
  obtain ⟨y,rfl⟩ := (l t).surjective x
  rw [← he,h.commute_scale S g hq hp hc,h₁,he,h.commute_scale S g hq hp hc]

end Heated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
