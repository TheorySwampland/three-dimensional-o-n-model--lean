module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Graph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Positive and negative increments on one graph can be priced separately.
The combined estimate holds even when the signal changes sign inside a single cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open NonGaussian Filter MeasureTheory Real Set StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource Pricing unit_cost expense)
open QFTInfra.Foundation (Point)
open Source.Expansion (affine Direct)
open Source.Strong.Local (cover count price split physical)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B C R H r : ℝ}
    {F : Frame} {f g : Point 2 → ℝ} {T : Finset Site} {P : Pricing F.ν B}

structure Signal (R H : ℝ) (f : Point 2 → ℝ) : Prop where
  compact : CompactSource f
  support : ∀ x, ‖x‖ > R → f x = 0
  bound : ∀ x, |f x| ≤ H

theorem Signal.nonneg (h : Signal R H f) : 0 ≤ H := (abs_nonneg _).trans (h.bound 0)

theorem Signal.blank (h : Signal R H f) (F : Frame) (r : ℝ) (z : Site) :
    Signal R H (F.blank r z f) := by
  refine ⟨h.compact.sub (h.compact.removed F r z),fun x hx => ?_,fun x => ?_⟩
  · simp [Frame.blank,Frame.removed,h.support x hx]
  have he := Equator.Quiet.Profile.Insertion.cut_mem r (x-F.position z)
  rw [Frame.blank,Pi.sub_apply,Frame.removed,← mul_one_sub,abs_mul,abs_of_nonneg
    (sub_nonneg.mpr he.2)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ he.1)).trans (h.bound x)

theorem Graph.signed (h : Graph F.ν B C) (ht : 0 ≤ F.t) (hρ : F.ρ ∈ Ioc (0:ℝ) 1)
    (hR : 1 ≤ R) (hf : PositiveSource f B)
    (hg : CompactSource g) (hs : ∀ x, ‖x‖ > R → g x = 0)
    (hb : ∀ x, 1458 * R^3 * |g x| ≤ 1) (hT : F.CoversField g T) :
    Price.Exponential T (F.site f) (F.field g) 1 (C+C) := by
  let a := fun x => |g x|
  let u := a+g
  let v := a-g
  have ha : CompactSource a := ⟨hg.integrable.abs,hg.compact.abs⟩
  have hu : CompactSource u := ⟨ha.integrable.add hg.integrable,ha.compact.add hg.compact⟩
  have hv := ha.sub hg
  have hR' := zero_le_one.trans hR
  have aux (w : Point 2 → ℝ) (hw : CompactSource w)
      (hr : ∀ x, w x ∈ Icc 0 (2 * |g x|)) :
      Price.Exponential T (F.site f) (F.field w) 1 C := by
    have hz (x) (hx : g x = 0) : w x = 0 := by
      have hh := hr x
      rw [hx,abs_zero,mul_zero] at hh
      exact le_antisymm hh.2 hh.1
    refine (h.estimate rfl ht hρ R hR f w hf hw (fun x => (hr x).1)
      (fun x hx => hz x (hs x hx)) (fun x => ?_)).2 T
        (fun x hx => hT x (fun he => hx (hz x he)))
    exact (mul_le_mul_of_nonneg_left (hr x).2 (by positivity : 0 ≤ 729*R^3)).trans
      (by linarith only [hb x])
  have h₁ := aux u hu fun x => by
    simp only [u,a,Pi.add_apply,mem_Icc]
    constructor <;> linarith only [le_abs_self (g x),neg_le_abs (g x)]
  have h₂ := aux v hv fun x => by
    simp only [v,a,Pi.sub_apply,mem_Icc]
    constructor <;> linarith only [le_abs_self (g x),neg_le_abs (g x)]
  have he : F.field u - F.field v = (2:ℝ) • F.field g := by
    rw [← Frame.field_sub hρ.1 hu.integrable hv.integrable,← Source.Deformation.field_scale]
    congr 1
    funext x
    simp only [u,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have ho := Frame.covered_field hρ.1 hg
  have h₃ := Price.envelope_bounded h₁.bounded 1
  have h₄ := Price.envelope_bounded h₂.bounded 1
  refine ⟨⟨one_pos,le_rfl⟩,ho,(Price.mean_mono _ _ (Price.envelope_bounded ho 1)
    (h₃.add h₄) ?_).trans ?_⟩
  · intro σ
    have hw := abs_sub (F.field u σ) (F.field v σ)
    rw [← Pi.sub_apply,he,Pi.smul_apply,smul_eq_mul,abs_mul,
      abs_of_pos (two_pos : (0:ℝ)<2)] at hw
    simp only [Price.envelope,Pi.add_apply,div_one]
    rcases le_total |F.field u σ| |F.field v σ| with hm|hm
    · exact (exp_le_exp.mpr (by linarith only [hm,hw] :
        2*|F.field g σ| ≤ 2*|F.field v σ|)).trans (le_add_of_nonneg_left (exp_pos _).le)
    exact (exp_le_exp.mpr (by linarith only [hm,hw] :
      2*|F.field g σ| ≤ 2*|F.field u σ|)).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [Price.mean_add _ _ h₃ h₄]
  exact add_le_add h₁.bound h₂.bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
