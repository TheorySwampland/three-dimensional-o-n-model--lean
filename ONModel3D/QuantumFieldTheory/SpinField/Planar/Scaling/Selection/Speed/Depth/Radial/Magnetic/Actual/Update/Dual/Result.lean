module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform price and a uniform tail for the same posterior row
on every outer panel. This also controls high-order insertions read
by the probability law, since we require no cancellation of that row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Actual.Update.Ring (Accurate input span Physical Step)
open Reverse (Test Row Cost normAt lift mass mass_nonneg)
open Real (exp)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η : ℝ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m s M n k a d R : ℕ} {δ D B c ρ : ℝ} {H : Layers A} {F : Row A s}
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

theorem reading_price (hh : Homogeneous q) (ht : K.push q = z)
    (hk : 0 < k) (hδ : 0 < δ) (hD : 0 < D) (hf : Decays q (input d k) δ D H)
    (hp : Priced z k a B F) (hB : 0 ≤ B) (hc' : 0 < c) (hρ : 2*c ≤ ρ)
    (hR : 1 ≤ R) (hr : ∀ j ≥ R, Accurate hc hq hz H d k j ρ) :
    Priced q (input d k) (a+3*d) (B*(2^a*mass a c + initial m d R a D))
      (reading hc hq d H F) := by
  intro n hn f
  let M := min s (R+span d*n)
  have hm : n ≤ M := le_min hn ((Nat.le_mul_of_pos_left _ (Ring.span_pos d)).trans
    (Nat.le_add_left _ _))
  have hs : M ≤ s := min_le_left _ _
  have h₁ := reading_tail hp hB hk hc' hρ hm hs (hc := hc) (hq := hq) (H := H)
    (d := d) (hz := hz) (by
      intro j hj hj'
      unfold M at hj
      exact ⟨by omega,by omega,hr j (by omega)⟩) f
  have h₂ := reading_start (hz := hz) hh ht hk hδ hD hf hp hB hm hs
    (min_le_right _ (R+span d*n)) (hc := hc) (hq := hq) f
  have h₃₀ (x y : ℝ) : |x| ≤ |x-y| + |y| := by simpa only [sub_zero] using abs_sub_le x y 0
  refine (h₃₀ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have h₃ : exp (-(c*M)) ≤ (1+(n:ℝ))^(a+3*d) :=
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))).trans
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have := mass_nonneg a c
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h₃ (by positivity)) hB)
      (Reverse.normAt_nonneg q (input d k) f)) le_rfl).trans_eq ?_
  ring

theorem result (h : Physical ν η) (m d k a : ℕ) (hk : 0 < k) (hδ : 0 < δ) (hD : 0 < D) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ R : ℕ,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {H : Layers A} {s : ℕ} {F : Row A s} {B : ℝ},
      Step ν hc q z η → Decays q (input d k) δ D H → Priced z k a B F → 0 ≤ B →
      Priced q (input d k) (a+3*d) (B*C) (reading hc hq d H F) ∧
      ∀ M ≥ R, ∀ (hs : M ≤ s) (n : ℕ), span d*n ≤ M → ∀ (hn : n ≤ M) (f : Test A n),
        |reading hc hq d H F (lift (hn.trans hs) f) -
          F (lift hs (posterior hc hq M d H (lift hn f)))| ≤
          B*(2^a*mass a c*exp (-(c*M)))*normAt q (input d k) f := by
  obtain ⟨ρ,hρ,hacc⟩ := h m d k hk δ hδ D
  obtain ⟨R,hR⟩ := eventually_atTop.1 (hacc.and (eventually_ge_atTop 1))
  have hr := (hR R le_rfl).2
  let c := ρ/2
  have hc' : 0 < c := by unfold c; positivity
  have he : 2*c ≤ ρ := by unfold c; linarith only
  have := initial_nonneg m d R a hD
  have := mass_nonneg a c
  refine ⟨c,hc',2^a*mass a c + initial m d R a D + 1,by positivity,R,?_⟩
  intro A _ _ _ _ q z K hc hq hz H s F B hs hf hp hB
  have ha (j : ℕ) (hj : R ≤ j) := (hR j hj).1 hc hq hz hs hf
  constructor
  · intro n hn f
    refine (reading_price hs.homogeneous hs.push hk hδ hD hf hp hB hc' he hr ha n hn f).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hB)
        (by positivity)) (Reverse.normAt_nonneg _ _ _)
  intro M hM hl n hn hn' f
  exact reading_tail hp hB hk hc' he hn' hl
    (fun j hj _ => ⟨hr.trans (hM.trans hj),hn.trans hj,ha j (hM.trans hj)⟩) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual
end
