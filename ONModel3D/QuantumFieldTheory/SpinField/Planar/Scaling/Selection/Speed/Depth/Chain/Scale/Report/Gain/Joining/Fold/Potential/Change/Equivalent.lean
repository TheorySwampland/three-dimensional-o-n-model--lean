module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Price.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Posterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An arbitrary layer expansion of a marked field gives the same block insertion up to an exponentially small tail. Absorb the finite posterior cost into half of the exponential spatial decay. Changing the layer representative of the distinguished field preserves the exact summed variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change

open Finset Filter MeasureTheory Reference UniqueCFT.Report
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays blockSum blockSum_apply canon canon_hasSum advance)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Actual.Update (Layers central vary)
open Actual.Update.Ring (rough rough_nonneg input input_le input_two vary_price Step)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {H U V : Layers A} {m N k d : ℕ} {δ D c C : ℝ}
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)

section

theorem block (hh : Homogeneous q) (m N : ℕ) (U : Layers A) :
    (Hilbert.tests q).expand (box (combine N m)) (central m N U) =
      blockSum hh m ((Hilbert.tests q).expand (box N) (partialWord U N)) := by
  have h : central m N U =
      ∑ u : ↥(box m), partialWord U N ∘ crop (move_inside u.property (child_room m N)) := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [h,← Meet.Correction.expand_apply,map_sum,blockSum_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [Meet.Correction.expand_apply,expand_crop hh]

include hq in
theorem local_error (hh : Homogeneous q) (hk : 2 ≤ k) (hδ : 0 < δ)
    (hU : Decays q k δ D U) (hV : Decays q k δ D V) (he : summed q U = summed q V)
    (m N : ℕ) :
    Moment (table q hq (box (combine N m))) k
      ((box m).card*(2*D*exp (-(δ*N)))) (central m N U - central m N V) := by
  have h₁ := tail (n := N) hδ hk hU le_rfl
  have h₂ := tail (n := N) hδ hk hV le_rfl
  rw [he] at h₁
  have ht := h₁.reverse.chain h₂ (by omega)
  have hs := Cell.block_bound hh (by omega : 1 ≤ k) ht m
  rw [map_sub,← block,← block,(Hilbert.tests q).expand_sub] at hs
  rw [← two_mul,← mul_assoc 2 D] at hs
  exact hs.word (by omega) hq

end

section

open Actual.Ancestor.Marginal.Price (Growth combined size)
open Actual.Ancestor.Marginal.Price.Growth (constant)

theorem fee (m d : ℕ) (hδ : 0 < δ) (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, rough m d N D * ((box m).card*(2*D*exp (-(δ*N)))) ≤
      exp (-(δ/2*N)) := by
  have hg : Growth (fun N _ => rough m d N D * ((box m).card*(2*D))) := by
    have hp := (constant (by positivity : (0:ℝ) ≤ 8*D)).mul
      (((constant zero_le_one).add (combined m)).pow 3)
    exact ((constant (Actual.Update.Fibre.price_nonneg d)).mul (hp.pow d)).mul (constant (by positivity : 0 ≤ ((box m).card:ℝ)*(2*D)))
  obtain ⟨a,C,hC,hg⟩ := hg
  have ht := ((isLittleO_pow_exp_pos_mul_atTop a (half_pos hδ)).const_mul_left
    (C*2^a)).comp_tendsto tendsto_natCast_atTop_atTop
  filter_upwards [ht.bound one_pos,eventually_ge_atTop 1] with N ht hN
  change ‖C*2^a*(N:ℝ)^a‖ ≤ 1*‖exp (δ/2*N)‖ at ht
  rw [one_mul,Real.norm_of_nonneg (Real.exp_pos _).le] at ht
  have hi : (1:ℝ)+(N:ℝ) ≤ 2*N := by
    linarith only [show (1:ℝ) ≤ N by exact_mod_cast hN]
  have h := (hg N 1 le_rfl).2
  rw [Actual.Ancestor.Marginal.Price.size,mul_one] at h
  have he := h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi a) hC.le)
  rw [mul_pow,← mul_assoc C] at he
  rw [← mul_assoc _ (2*D),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (he.trans ((le_abs_self _).trans ht))
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end

section

variable [Nonempty A]

include hq hz in
theorem equal (hh : Homogeneous q) (hp : K.push q = z) (hδ : 0 < δ) (hD : 0 < D)
    (hH : Decays q (input d 2) δ D H)
    (hU : Decays q (input d 2) δ D U) (hV : Decays q (input d 2) δ D V)
    (he : summed q U = summed q V) (hc' : 0 < c)
    (hu : Decays z 2 c C (increment hc hq d H U))
    (hv : Decays z 2 c C (increment hc hq d H V)) :
    summed z (increment hc hq d H U) = summed z (increment hc hq d H V) := by
  refine Overlap.common (half_pos hδ) hc' hu hv hz ?_
  filter_upwards [fee m d hδ hD] with N hN
  have hk : 2 ≤ 2^(d+1)*2 := input_two d (by decide)
  have h := local_error hq hh hk hδ (hU.mono (input_le d 2) le_rfl le_rfl)
    (hV.mono (input_le d 2) le_rfl le_rfl) he m N
  have hg := (vary_price hc hq hz hh hp (by decide : 0 < 2) hδ hD hH h).mono hN
  rw [map_sub] at hg
  exact hg

include hq hz in
theorem centered (hh : Homogeneous q) (hp : K.push q = z) (hδ : 0 < δ) (hD : 0 < D)
    (hH : Decays q (input d 2) δ D H)
    (hU : Decays q (input d 2) δ D U) (hV : Decays q (input d 2) δ D V)
    (he : summed q U = summed q V) (hc' : 0 < c)
    (hu : Decays z 2 c C (increment hc hq d H U))
    (hv : Decays z 2 c C (increment hc hq d H V)) :
    summed z (forward hc hq z d H U) = summed z (forward hc hq z d H V) := by
  exact Exact.equal_centered hz hc' hu hv (equal hc hq hz hh hp hδ hD hH hU hV he hc' hu hv)

include hq hz in
theorem leading (hh : Homogeneous q) (ht : K.push q = z)
    (hd : 0 < δ) (hU : Decays q 2 δ D U) (he : 0 < c)
    (hf : Decays z 2 c C (increment hc hq 0 H U)) :
    summed z (increment hc hq 0 H U) = advance hh hq ht (summed q U) := by
  have h : increment hc hq 0 H U = increment hc hq 0 U U := by
    refine congrArg Actual.Update.Field.increment (funext fun N => funext fun u => ?_)
    simp only [mixed,vary,Meet.Coefficient.backward_apply,Meet.Taylor.zero]
  rw [h] at hf ⊢
  exact Overlap.leading hc hq hz hh ht hd hU he hf

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Change
end
