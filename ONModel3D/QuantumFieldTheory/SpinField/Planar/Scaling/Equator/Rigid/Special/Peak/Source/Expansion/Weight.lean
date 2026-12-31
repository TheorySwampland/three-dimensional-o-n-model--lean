module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Linear
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound every Taylor coefficient by two actual positive source
readings. Only a bounded scalar function of the perturbed field
is left against each exponential, even for signed observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Stress.Fixed
open scoped Topology

def affine (f g : Point 2 → ℝ) (t : ℝ) := f + t • g

def raw (F : Frame) (f : Point 2 → ℝ) (X : Observable) :=
  ∫ σ, X σ * F.weight f σ ∂F.ν.toMeasure

def unit (n : ℕ) (x : ℝ) := (x^n / n.factorial) / (exp x + exp (-x))

def Test (F : Frame) (f g : Point 2 → ℝ) (X : Observable) (B : ℝ) : Prop :=
  ∀ t : ℝ, |t| = 1 → ∀ h : ℝ → ℝ, Continuous h → (∀ x, |h x| ≤ 1) →
    |raw F (affine f g t) (X * (h ∘ F.field g))| ≤ B

variable {F : Frame} {f g : Point 2 → ℝ} {X : Observable} {B : ℝ}

theorem continuous_unit (n : ℕ) : Continuous (unit n) :=
  ((continuous_id.pow n).div_const _).div (continuous_id.rexp.add continuous_id.neg.rexp)
    (fun _ => (add_pos (exp_pos _) (exp_pos _)).ne')

theorem unit_le (n : ℕ) (x : ℝ) : |unit n x| ≤ 1 := by
  have hp := add_pos (exp_pos x) (exp_pos (-x))
  rw [unit,abs_div,abs_of_pos hp,div_le_one hp,abs_div,abs_pow,Nat.abs_cast]
  refine (Real.pow_div_factorial_le_exp |x| (abs_nonneg _) n).trans ?_
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_nonneg_right (exp_pos _).le
  rw [abs_of_nonpos h]
  exact le_add_of_nonneg_left (exp_pos _).le

theorem compact (hf : CompactSource f) (hg : CompactSource g) (t : ℝ) :
    CompactSource (affine f g t) :=
  ⟨hf.integrable.add (hg.integrable.smul t),hf.compact.add (hg.compact.smul_left (f := fun _ => t))⟩

theorem field (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g) (t : ℝ) :
    F.field (affine f g t) = F.field f + t • F.field g := by
  rw [show affine f g t = f - (-t) • g by rw [affine,neg_smul,sub_neg_eq_add],
    Frame.field_sub hρ hf.integrable (hg.integrable.smul _),Deformation.field_scale,
    neg_smul,sub_neg_eq_add]

theorem weight (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g) (t : ℝ)
    (σ : SpinConfiguration 2) :
    F.weight (affine f g t) σ = F.weight f σ * exp (t * F.field g σ) := by
  rw [Frame.weight,Frame.weight,field hρ hf hg,Pi.add_apply,Pi.smul_apply,smul_eq_mul,exp_add]

theorem coefficient (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g)
    (hX : IsBoundedObservable X) (n : ℕ) :
    let Y := X * (unit n ∘ F.field g)
    Gap.Pressure.term F.ν (X * F.weight f) (F.field g) n =
      raw F (affine f g 1) Y + raw F (affine f g (-1)) Y := by
  intro Y
  have hy : IsBoundedObservable Y :=
    hX.mul (.of_continuous ((continuous_unit _).comp (Cloud.field_continuous hρ hg)))
  have hi (t : ℝ) := (hy.mul (Frame.covered_weight hρ (compact hf hg t))).integrable F.ν
  rw [Gap.Pressure.term,Gap.pairing,← integral_div,raw,raw,← integral_add (hi _) (hi _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Y,Pi.mul_apply,Function.comp_apply,weight hρ hf hg,one_mul,neg_one_mul,unit]
  have hp := add_pos (exp_pos (F.field g σ)) (exp_pos (-F.field g σ))
  field_simp

theorem Test.series (h : Test F f g X B) (hρ : 0 < F.ρ) (hf : CompactSource f)
    (hg : CompactSource g) (hX : IsBoundedObservable X) :
    Series (B+B) (fun t => raw F (affine f g t) X) := by
  refine ⟨Gap.Pressure.term F.ν (X * F.weight f) (F.field g),fun n => ?_,fun t _ => ?_⟩
  · rw [coefficient hρ hf hg hX n]
    exact (abs_add_le ..).trans (add_le_add (h 1 abs_one _ (continuous_unit n) (unit_le n))
      (h (-1) (by simp) _ (continuous_unit n) (unit_le n)))
  have he := Gap.Pressure.real_expansion F.ν (hX.mul (Frame.covered_weight hρ hf))
    ((continuous_const (y := t)).mul (Cloud.field_continuous hρ hg))
  simp only [Gap.pairing,Pi.mul_apply] at he
  simp only [raw,weight hρ hf hg,← mul_assoc]
  refine he.congr_fun fun n => ?_
  rw [Gap.Pressure.term,Gap.pairing,div_mul_eq_mul_div,← integral_mul_const]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Pi.mul_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
