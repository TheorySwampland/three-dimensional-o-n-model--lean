module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Polar
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Align.Extend
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Approximate local contractions by averages of lifted unitaries.
One unitary is left over at each step, so the norm loss in the average
is bounded by twice the reciprocal of the number of steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift

open Filter
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Recover
open scoped InnerProductSpace Topology
attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index} {P : Patch} {J : H →ₗᵢ[ℂ] Space V Wave.Layer}
    {M : VonNeumannAlgebra H} {A B : H →L[ℂ] H} {s : Finset H} {C D : ℝ}

open Equator.Quiet.Level.Read.Align (strict_split)
attribute [local instance] Equator.Quiet.Level.Read.Align.closed

variable [Nontrivial H] {U : Ultrafilter ℕ} (hV : (V : Filter Index) ≤ mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p) (hl : Localized V J P M)

include hV hP hl

private theorem partial_sum (hA : A ∈ M) (ha : ‖A‖ < 1) (s : Finset H) (n : ℕ) :
    ∃ (B : H →L[ℂ] H) (u : unitary M.toStarSubalgebra),
      Fits J P s B ((n:ℝ)+1) ∧ B + u.val.val = 1 + ((n:ℂ)+1) • A := by
  let a : M.toStarSubalgebra := ⟨A,hA⟩
  have ha' : ‖a‖ < 1 := ha
  have hw (w : unitary M.toStarSubalgebra) : Fits J P s w.val.val 1 :=
    Fits.of_unitary hV hP hl w.val.property
      (Unitary.map_mem M.toStarSubalgebra.subtype w.property) s
  induction n with
  | zero =>
    obtain ⟨v,w,h⟩ := strict_split ha' 1
    refine ⟨v.val.val,w,?_,?_⟩
    · simpa only [Nat.cast_zero,zero_add] using hw v
    rw [Nat.cast_zero,zero_add,one_smul]
    exact congrArg Subtype.val h
  | succ n ih =>
    obtain ⟨B,u,hB,he⟩ := ih
    obtain ⟨v,w,h⟩ := strict_split ha' u
    have hv : v.val.val + w.val.val = u.val.val + A := congrArg Subtype.val h
    refine ⟨B + v.val.val,w,?_,?_⟩
    · rw [Nat.cast_succ]
      exact hB.add (hw v)
    rw [add_assoc,hv,← add_assoc,he,Nat.cast_succ,add_smul (_+_ : ℂ),one_smul,add_assoc]

private theorem strict_average (hA : A ∈ M) (ha : ‖A‖ < 1) (s : Finset H)
    {ε : ℝ} (he : 0 < ε) : ∃ B, Fits J P s B 1 ∧ ‖B - A‖ ≤ ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2 / ε)
  obtain ⟨B,u,hB,h⟩ := partial_sum hV hP hl hA ha s n
  have hc : 0 < (n:ℝ)+1 := by positivity
  let z := (n:ℂ)+1
  have hz : z ≠ 0 := by unfold z; exact_mod_cast hc.ne'
  have hnz : ‖z⁻¹‖ = ((n:ℝ)+1)⁻¹ := by
    rw [norm_inv,show z = (((n:ℝ)+1 : ℝ) : ℂ) by simp [z],Complex.norm_real,
      Real.norm_of_nonneg hc.le]
  refine ⟨z⁻¹ • B,?_,?_⟩
  · have hs := hB.scale z⁻¹
    rwa [hnz,inv_mul_cancel₀ hc.ne'] at hs
  have hx : B - z • A = 1 - u.val.val := sub_eq_sub_iff_add_eq_add.mpr h
  have hu : ‖u.val.val‖ = 1 := CStarRing.norm_coe_unitary u
  rw [← inv_smul_smul₀ hz A,← smul_sub,hx,norm_smul,hnz,inv_mul_le_iff₀ hc]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,hu]
  linarith only [(div_lt_iff₀ he).mp hn,he]

theorem approximate (hA : A ∈ M) (ha : ‖A‖ ≤ 1) (s : Finset H)
    {ε : ℝ} (he : 0 < ε) : ∃ B, Fits J P s B 1 ∧ ‖B - A‖ ≤ ε := by
  let r : ℝ := (1+ε/2)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hm : (r:ℂ) • A ∈ M := M.toStarSubalgebra.smul_mem hA _
  have hb : ‖(r:ℂ) • A‖ < 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact (mul_le_of_le_one_right hr.le ha).trans_lt hr'
  obtain ⟨B,hB,h⟩ := strict_average hV hP hl hm hb s (half_pos he)
  refine ⟨B,hB,(norm_sub_le_norm_sub_add_norm_sub _ ((r:ℂ) • A) _).trans ?_⟩
  have hs : ‖(r:ℂ) • A - A‖ ≤ ε/2 := by
    rw [show (r:ℂ) • A - A = ((r:ℂ)-1) • A by rw [sub_smul,one_smul],norm_smul,← Complex.ofReal_one,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hr')]
    refine (mul_le_of_le_one_right (by linarith only [hr']) ha).trans ?_
    have he' : r * (1+ε/2) = 1 := inv_mul_cancel₀ (by positivity)
    linarith only [he',mul_le_mul_of_nonneg_right hr'.le he.le]
  exact (add_le_add h hs).trans_eq (add_halves ε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift
end
