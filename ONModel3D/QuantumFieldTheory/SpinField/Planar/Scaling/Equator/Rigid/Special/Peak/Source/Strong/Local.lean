module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Local.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform two-sided comparison of partition functions along
a compact perturbation of sufficiently small height. The power
three accounts for the number of unit patches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Local

open NonGaussian Filter MeasureTheory Real Set StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing)
open QFTInfra.Foundation (Point)

open Expansion (affine)
open Equator.Quiet.Profile.Insertion (unit_cost expense)

private theorem reverse {F : Frame} {C t : ℝ} {f g : Point 2 → ℝ}
    (hC : 0 < C) (hρ : 0 < F.ρ) (hf : CompactSource f) (hg : CompactSource g)
    (h : F.mass (affine f g (-t)) ≤ C * F.mass f) :
    F.mass f ≤ C * F.mass (affine f g t) := by
  have hh : 2*C*F.mass f ≤ C^2 * F.mass (affine f g t) + F.mass (affine f g (-t)) := by
    have hi (s : ℝ) := (Frame.covered_weight hρ (Expansion.compact hf hg s)).integrable F.ν
    unfold Frame.mass
    rw [← integral_const_mul,← integral_const_mul,← integral_add ((hi t).const_mul _) (hi (-t))]
    refine integral_mono (((Frame.covered_weight hρ hf).integrable _).const_mul _)
      (((hi t).const_mul _).add (hi (-t))) fun σ => ?_
    rw [Expansion.weight hρ hf hg,Expansion.weight hρ hf hg,neg_mul,exp_neg]
    let p := exp (t * F.field g σ)
    have hp : 0 < p := exp_pos _
    have he : 2*C ≤ C^2 * p + p⁻¹ := by
      apply le_of_mul_le_mul_right _ hp
      rw [add_mul,inv_mul_cancel₀ hp.ne']
      nlinarith only [sq_nonneg (C*p - 1)]
    refine (mul_le_mul_of_nonneg_right he (show 0 ≤ F.weight f σ from (exp_pos _).le)).trans_eq ?_
    unfold p
    ring
  apply le_of_mul_le_mul_left _ hC
  linarith only [hh,h]

theorem partition (ν : ProbabilityMeasure (SpinConfiguration 2)) {B : ℝ}
    (hB : 1 ≤ B) (P : Pricing ν B) :
    ∃ C ≥ (1:ℝ), ∃ n : ℕ, ∀ (F : Frame) (hν : F.ν = ν) {u : ℝ},
      F.Ready (hν.symm ▸ P) u → ∀ R ≥ (1:ℝ), ∀ f g : Point 2 → ℝ,
      PositiveSource f B → PositiveSource g B →
      (∀ x, ‖x‖ > R → g x = 0) → (∀ x, C*R^n*g x ≤ 1) →
      ∀ t : ℝ, |t| ≤ 1 →
      F.mass (affine f g t) ≤ C * F.mass f ∧ F.mass f ≤ C * F.mass (affine f g t) := by
  obtain ⟨K,hK,hk⟩ := unit_cost P.free
  have hB' := zero_le_one.trans hB
  obtain ⟨M,hM,hm⟩ := uniform P.free (mul_nonneg hB' hK.le)
  let C := max 729 M
  have hc : M ≤ C := le_max_right ..
  refine ⟨C,hM.trans hc,3,?_⟩
  intro F hν u hr R hR f g hf hg hcut hsmall
  let n := ⌈3*R⌉₊
  let m := ((box n).card : ℝ)
  have hp : 0 < m := (count hR).1
  have hR' := zero_le_one.trans hR
  have he : m ≤ C * R^3 := (count hR).2.trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hy : PositiveSource (m • g) B := by
    refine ⟨⟨hg.integrable.smul _,hg.compact.smul_left (f := fun _ => m)⟩,fun x => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul]
    exact ⟨mul_nonneg hp.le (hg.nonneg x),
      (mul_le_mul_of_nonneg_right he (hg.nonneg x)).trans ((hsmall x).trans hB)⟩
  let s := ⌈exp F.t⌉₊
  have hs : 0 < s := Nat.ceil_pos.mpr (exp_pos _)
  have hρ := hr.smooth
  have hd : F.CoversField (m • g) (box (n*s)) :=
    cover hR hr.time (by linarith only [hr.radius,hr.room,hr.small])
      (fun x hx => by simp [hcut x hx])
  have hu := Report.unit_pos P.free hs
  have ha : F.cellUnit * Report.unit ν s ≤ K := by
    rw [Frame.cellUnit,hν]
    simpa only [one_mul,expense,one_rpow,mul_one] using
      hk F.t 1 ⟨one_pos,le_rfl⟩ (by rw [one_mul]; exact one_le_exp hr.time)
  have bound {w : Point 2 → ℝ} (hw : PositiveSource w B) (y : Site) :
      F.site w y ≤ B*K / Report.unit ν s := by
    rw [le_div_iff₀ hu]
    refine (mul_le_mul_of_nonneg_right (hw.site_le hρ y) hu.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha hB'
  have hfree : IsFreeBoundaryState betaChi F.ν := by rw [hν]; exact P.free
  have upper (t : ℝ) (ht : |t| ≤ 1) : F.mass (affine f g t) ≤ C * F.mass f := by
    refine physical hfree hρ hf.toCompactSource hg.toCompactSource hs hp ht hd fun D x => ?_
    exact (price hm hs (Frame.site_nonneg hρ hf.nonneg) (Frame.site_nonneg hρ hy.nonneg)
      (bound hf) (bound hy) D x).trans hc
  intro t ht
  exact ⟨upper t ht,reverse (zero_lt_one.trans_le (hM.trans hc)) hρ hf.toCompactSource
    hg.toCompactSource (upper (-t) (by rwa [abs_neg]))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Local
end
