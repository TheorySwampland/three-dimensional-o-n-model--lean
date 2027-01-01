module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Resolve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Plane
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Tactic.Ring

/-! At fixed positive separation the cutoff variation is a linear functional on all smooth bounded directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

variable {P : LengthPair} {d T C ε : ℝ} {z : Point 2}

def reading (P : LengthPair) (d T ε : ℝ) (z : Point 2) (b : Point 2 → ℝ) :=
  Cap.outside ε z * Cap.slope (unitField P d) d T z b

theorem reading_zero (hε : 0 < ε) (hz : chord 0 z ≤ ε) (P : LengthPair) (d T : ℝ)
    (f : Point 2 → ℝ) : reading P d T ε z f = 0 := by
  rw [reading,Cap.outside_zero hε hz,zero_mul]

theorem slope_smul (F : PairField) (d T : ℝ) (z : Point 2) (b : Point 2 → ℝ) (a : ℝ) :
    Cap.slope F d T z (a • b) = a * Cap.slope F d T z b := by
  have he : Cap.profile F d T z (a • b) = fun t => Cap.profile F d T z b (a*t) := by
    funext t
    refine congrArg (F z) (funext fun q => ?_)
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm t a,← mul_assoc a]
  rw [Cap.slope,he,deriv_comp_mul_left,mul_zero,smul_eq_mul]
  rfl

theorem slope_add (hp : DifferentiablePair P) (hd : d ≠ 0) (hT : 0 < T)
    (hz : z ≠ 0) {f g : Point 2 → ℝ} (hf : SmoothTest f) (hg : SmoothTest g) :
    Cap.slope (unitField P d) d T z (f+g) = Cap.slope (unitField P d) d T z f +
      Cap.slope (unitField P d) d T z g := by
  have hs : DifferentiableAt ℝ (Cap.surface (unitField P d) d T z (f+g) g) 0 := by
    rw [surface_eq P hd hT]
    exact hp z hz _ _ _ (hf.add hg) hg
  have he := Cap.slope_sub hs
  rw [add_sub_cancel_right] at he
  exact (eq_sub_iff_add_eq.mp he).symm

theorem control (hp : DifferentiablePair P) (hd : d ≠ 0) (hT : 0 < T)
    (hε : 0 < ε) (hC : 0 ≤ C)
    (h : ε < chord 0 z → ∀ f, Vanishes z f →
      |Cap.slope (unitField P d) d T z f| ≤ ∫ q, |f q| * price C z q) :
    Control z C (reading P d T ε z) := by
  rcases le_or_gt (chord 0 z) ε with hz|hz
  · refine ⟨hC,fun _ _ => ?_,fun _ _ => ?_,fun _ => ?_⟩
    · simp [reading_zero hε hz]
    · simp [reading_zero hε hz]
    rw [reading_zero hε hz,abs_zero]
    exact integral_nonneg fun q => mul_nonneg (abs_nonneg _) (Diagonal.price_nonneg hC z q)
  have hn : z ≠ 0 := fun he => by rw [he,Cap.chord_self] at hz; exact hz.not_ge hε.le
  refine ⟨hC,fun hf hg => ?_,fun _ _ => ?_,fun {f} hf => ?_⟩
  · rw [reading,slope_add hp hd hT hn hf hg,mul_add]; rfl
  · rw [reading,slope_smul,mul_left_comm]; rfl
  rw [reading,abs_mul,abs_of_nonneg (Cap.outside_mem ε z).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Cap.outside_mem ε z).2).trans (h hz f hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
