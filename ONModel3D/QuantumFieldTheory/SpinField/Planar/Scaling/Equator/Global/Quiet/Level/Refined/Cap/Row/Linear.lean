module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Response
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Affinity of the measured form gives a real linear vacuum
response on every prepared vector. No continuity of the form
is assumed for this algebraic step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row

open UniqueCFT.Entropy.PulseWord.Algebra (expect expect_apply)
open Refined.Blend (Affine Prepared)
open Corner.Mix (Together)
open Cap.Local (response)
open Read.Mix (expect_smul)
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x y : H} {F : H → ℝ} {r : ℝ}

theorem origin (M : VonNeumannAlgebra H) (Ω : H) : Prepared M Ω Ω :=
  ⟨1,one_mem _,rfl⟩

theorem parallelogram (h : Affine M Ω F) (hx : Prepared M Ω x) (hy : Prepared M Ω y) :
    F (x+y) + F (x-y) = 2*F x + 2*F y := by
  have ht : Together M (x+y) (x-y) (((Real.sqrt 2:ℝ):ℂ) • x) (((Real.sqrt 2:ℝ):ℂ) • y) := by
    intro a _
    rw [expect_smul,expect_smul,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    simp only [expect_apply,map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,
      inner_sub_right,Complex.ofReal_ofNat]
    ring
  have he := h.pair (hx.add hy) (hx.sub hy) (hx.smul _) (hy.smul _) ht
  rwa [h.scale hx _ (Real.sqrt_pos.mpr two_pos),h.scale hy _ (Real.sqrt_pos.mpr two_pos),
    Real.sq_sqrt (by norm_num)] at he

theorem midpoint (h : Affine M Ω F) (hx : Prepared M Ω x) (hy : Prepared M Ω y) :
    response F Ω (x+y) + response F Ω (x-y) = 2 * response F Ω x := by
  have hp := parallelogram h ((origin M Ω).add hx) hy
  have hm := parallelogram h ((origin M Ω).sub hx) hy
  unfold response
  rw [← add_assoc Ω x y,← sub_sub Ω x y,show Ω+(x-y) = Ω+x-y by abel,show Ω-(x-y) = Ω-x+y by abel]
  linarith only [hp,hm]

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem neg (F : H → ℝ) (Ω x : H) : response F Ω (-x) = -response F Ω x := by
  rw [response,response,sub_neg_eq_add,← sub_eq_add_neg]
  ring

theorem add (h : Affine M Ω F) (hx : Prepared M Ω x) (hy : Prepared M Ω y) :
    response F Ω (x+y) = response F Ω x + response F Ω y := by
  have hp := midpoint h hx hy
  have hm := midpoint h hy hx
  rw [add_comm y,← neg_sub x y,neg] at hm
  linarith only [hp,hm]

theorem positive (h : Affine M Ω F) (hx : Prepared M Ω x) (hr : 0 < r) :
    response F Ω ((r:ℂ) • x) = r * response F Ω x := by
  have ht : Together M (Ω+(r:ℂ) • x) (((Real.sqrt r:ℝ):ℂ) • (Ω-x))
      (Ω-(r:ℂ) • x) (((Real.sqrt r:ℝ):ℂ) • (Ω+x)) := by
    intro a _
    rw [expect_smul,expect_smul,← Complex.ofReal_pow,Real.sq_sqrt hr.le]
    simp only [expect_apply,map_add,map_sub,map_smul,inner_add_left,inner_add_right,
      inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    ring
  have hv := origin M Ω
  have he := h.pair (hv.add (hx.smul _)) ((hv.sub hx).smul _) (hv.sub (hx.smul _))
    ((hv.add hx).smul _) ht
  rw [h.scale (hv.sub hx) _ (Real.sqrt_pos.mpr hr),h.scale (hv.add hx) _ (Real.sqrt_pos.mpr hr),
    Real.sq_sqrt hr.le] at he
  unfold response
  linarith only [he]

theorem scale (h : Affine M Ω F) (hx : Prepared M Ω x) (r : ℝ) :
    response F Ω (r • x) = r * response F Ω x := by
  rcases lt_trichotomy r 0 with hr|rfl|hr
  · have hh := positive h hx (neg_pos.mpr hr)
    rw [Complex.coe_smul,neg_smul,neg,neg_mul,neg_inj] at hh
    exact hh
  · simp [response]
  simpa only [Complex.coe_smul] using positive h hx hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Row
