module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Read

/-! Read bounds of polynomial times exponential growth from vertical rectangles with a fixed width. The power of four accommodates two harmonic spectral cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip

open Filter Set Metric NonzeroQFT
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularVerticalStrip)
open Critical.Rotation (window pane)
open scoped Topology
variable {p : ℝ → ℂ} {w b D s : ℝ} {F : ℕ → ℂ → ℂ}

open Real (exp)
open Complex (I)
variable {a t C : ℝ}

def growth (a y : ℝ) := (1+y)^4 * exp (a*y)

def At (a : ℝ) (p : ℝ → ℂ) (t : ℝ) : Prop :=
  ∃ (r C : ℝ) (G : ℂ → ℂ), 0 < r ∧ 0 ≤ C ∧
    DifferentiableOn ℂ G (angularVerticalStrip t r) ∧
    (∀ x : ℝ, |x-t| < r → G x = p x) ∧
    ∀ z ∈ angularVerticalStrip t r, ‖G z‖ ≤ C * growth a |z.im|

theorem of_steps (hw : 0 < w) (hC : 0 < C)
    (h : ∀ b > 0, ∃ F, Steps p w b (Real.pi/w) (C * growth a b) F) : At a p 0 := by
  choose u hu using fun b : Ioi (0:ℝ) => h b b.property
  obtain ⟨G,hd,he,hl⟩ := Steps.glue hw (A := fun b => C * growth a b) hu
  have hsub : MapsTo (fun x : ℝ => (x : ℂ)) (Icc (-(w/2)) (w/2)) (angularVerticalStrip 0 w) := by
    intro x hx
    change |(x:ℂ).re - 0| < w
    rw [Complex.ofReal_re,sub_zero]
    exact (abs_le.mpr hx).trans_lt (half_lt_self hw)
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuousOn.comp Complex.continuous_ofReal.continuousOn hsub)
  have hf : 0 < Real.pi/w := div_pos Real.pi_pos hw
  have hfreq : Real.pi/w * (w/2) = Real.pi/2 := by field_simp
  refine ⟨w/2,max K (C*21),G,half_pos hw,le_trans (by positivity) (le_max_right _ _),
    hd.mono (fun _ hz => lt_trans hz (half_lt_self hw)),
    fun x hx => he x ((by simpa using hx : |x| < w/2).trans (half_lt_self hw)),?_⟩
  intro z hz
  change |z.re-0| < w/2 at hz
  rw [sub_zero] at hz
  by_cases hzero : z.im = 0
  · have hzre : (z.re : ℂ) = z := Complex.ext rfl (by simp [hzero])
    have hh : ‖G (z.re : ℂ)‖ ≤ K := hK z.re (abs_le.mp hz.le)
    simpa [growth,hzero,hzre] using hh.trans (le_max_left K (C*21))
  let b := |z.im|
  have hb : 0 < b := abs_pos.mpr hzero
  let r : ℝ := if 0 < z.im then 1 else -1
  have hr : |r| = 1 := by unfold r; split <;> norm_num
  have hr' : r*b = z.im := by
    unfold r b
    split_ifs with h'
    · rw [abs_of_pos h',one_mul]
    rw [abs_of_nonpos (le_of_not_gt h')]
    ring
  have hv := (hu ⟨b,hb⟩).at_height hw hb hf hfreq hz hr (hl ⟨b,hb⟩)
  change ‖G ((z.re:ℂ) + ((r*b:ℝ):ℂ)*I)‖ ≤ C * growth a b * (1+20*(1+0)) at hv
  rw [hr',Complex.re_add_im] at hv
  refine hv.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (le_max_right K (C*21)) (show 0 ≤ growth a b by unfold growth; positivity)))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip
end
