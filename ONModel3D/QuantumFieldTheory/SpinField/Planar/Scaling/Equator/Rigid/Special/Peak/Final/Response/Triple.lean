module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A source and two unmasked point probes can share the exponential
budget without any sign condition on the perturbed source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

open Stress.Fixed
open Price (Exponential envelope envelope_bounded mean mean_mono mean_smul mean_add)

variable {I : Finset Site} {α : Site → ℝ} {X Y Z O : Observable}

theorem lower (h : Exponential I α X r C) : 1 ≤ C := by
  have hb : IsBoundedObservable (1 : Observable) := .of_continuous continuous_const
  have hm : mean I α 1 = 1 := by
    rw [Price.mean_eq]
    simp only [Pi.one_apply,one_mul]
    exact div_self (Price.mass_pos I α).ne'
  rw [← hm]
  refine (mean_mono I α hb (envelope_bounded h.bounded _) ?_).trans h.bound
  intro σ
  exact Real.one_le_exp (mul_nonneg (div_nonneg zero_le_two h.range.1.le) (abs_nonneg _))

private theorem half (x : ℝ) : |x| ≤ exp (|x| / 2) := by
  have h := add_one_le_exp (|x| / 2 - 1)
  rw [exp_sub,le_div_iff₀ (exp_pos _)] at h
  nlinarith only [h,Real.exp_one_gt_d9,abs_nonneg x]

private theorem absorb {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1) (x : ℝ) :
    2*|x| ≤ 2/r*|x| :=
  mul_le_mul_of_nonneg_right (le_div_iff₀ hr.1 |>.mpr
    (mul_le_of_le_one_right zero_le_two hr.2)) (abs_nonneg _)

private theorem triple (hr : r ∈ Ioc (0:ℝ) 1) (hs : t ∈ Ioc (0:ℝ) 1)
    (hu : u ∈ Ioc (0:ℝ) 1) (x y z : ℝ) :
    |x| * |y| * exp |z| ≤ exp (2/r*|x|) + exp (2/t*|y|) + exp (2/u*|z|) := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (half x) (half y)
    (abs_nonneg _) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add]
  by_cases h : |x| ≤ |z| ∧ |y| ≤ |z|
  · exact (exp_le_exp.mpr ((show |x|/2+|y|/2+|z| ≤ 2*|z| by
      linarith only [h.1,h.2]).trans (absorb hu _))).trans (le_add_of_nonneg_left (by positivity))
  apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
  rcases le_total |x| |y| with hxy|hyx
  · have hy : |z| ≤ |y| := le_of_not_gt fun hz => h ⟨hxy.trans hz.le,hz.le⟩
    exact (exp_le_exp.mpr ((show |x|/2+|y|/2+|z| ≤ 2*|y| by
      linarith only [hy,hxy]).trans (absorb hs _))).trans (le_add_of_nonneg_left (exp_pos _).le)
  have hx : |z| ≤ |x| := le_of_not_gt fun hz => h ⟨hz.le,hyx.trans hz.le⟩
  exact (exp_le_exp.mpr ((show |x|/2+|y|/2+|z| ≤ 2*|x| by
    linarith only [hx,hyx]).trans (absorb hr _))).trans (le_add_of_nonneg_right (exp_pos _).le)

theorem triple_mean (hx : Exponential I α X r L) (hy : Exponential I α Y t L)
    (hz : Exponential I α Z u C) (ho : IsBoundedObservable O) (hM : 0 ≤ M)
    (h : ∀ σ, |O σ| ≤ M * (|X σ| * |Y σ| * exp |Z σ|)) :
    mean I α (fun σ => |O σ|) ≤ M * ((L+1)*(L+1)*C) := by
  have ha := envelope_bounded hx.bounded r
  have hb := envelope_bounded hy.bounded t
  have hc := envelope_bounded hz.bounded u
  refine (mean_mono I α ho.abs (((ha.add hb).add hc).smul M)
    (fun σ => (h σ).trans (mul_le_mul_of_nonneg_left (triple hx.range hy.range hz.range ..)
      hM))).trans ?_
  rw [mean_smul,mean_add _ _ (ha.add hb) hc,mean_add _ _ ha hb]
  refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add hx.bound hy.bound) hz.bound).trans ?_) hM
  nlinarith only [mul_nonneg (sq_nonneg L) (zero_le_one.trans (lower hz)),
    mul_nonneg (zero_le_one.trans (lower hx)) (sub_nonneg.mpr (lower hz))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
