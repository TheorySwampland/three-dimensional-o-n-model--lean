module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.WeightedLaw
public import Mathlib.Tactic.Linarith

/-! The unit-interval profile of a one-site potential in os/contraction.md,
lines 118–143 and 160. In the height coordinate T = 1 - 2u the reference
measure is uniform. The tilted product retains its full mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three

open MeasureTheory Set
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

def flat : Multi.Profile := by
  have he : Multi.positivePart (1 : ℝ → ℝ) = Icc 0 1 := by
    ext u
    simp [Multi.positivePart]
  refine ⟨1, fun _ _ => zero_le_one, measurable_const, ⟨1,fun _ _ => le_rfl⟩, ?_, ?_⟩
  · rw [he, interior_Icc]
    exact nonempty_Ioo.mpr zero_lt_one
  · rw [he]
    exact concaveOn_const (Real.log 1) (convex_Icc _ _)

theorem flat_apply (u : ℝ) : flat.val u = 1 := rfl

theorem lineLaw_flat : Multi.lineLaw flat = volume := by
  simp only [Multi.lineLaw, flat_apply, ENNReal.ofReal_one]
  exact withDensity_one

variable {W : ℝ → ℝ}

def profile (hc : Continuous W) (hq : ConcaveOn ℝ (Icc (-1 : ℝ) 1) W) : Multi.Profile := by
  let f := fun u : ℝ => Real.exp (W (1-2*u))
  have hf : Continuous f :=
    (hc.comp (continuous_const.sub (continuous_const.mul continuous_id))).rexp
  have hm {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 1-2*u ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith only [hu.1,hu.2]
  have hl : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun u => Real.log (f u)) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro u hu v hv a b ha hb hs
    simp only [f, Real.log_exp]
    rw [show 1 - 2 * (a • u + b • v) = a • (1-2*u) + b • (1-2*v) by
      simp only [smul_eq_mul]; linarith only [hs]]
    exact hq.2 (hm hu) (hm hv) ha hb hs
  have hw := Needle.multiply_profile flat hf (fun _ _ => Real.exp_pos _) hl
  rw [show flat.val = 1 from rfl, one_mul] at hw
  exact ⟨f,hw⟩

theorem profile_apply (hc : Continuous W) (hq : ConcaveOn ℝ (Icc (-1 : ℝ) 1) W) (u : ℝ) :
    (profile hc hq).val u = Real.exp (W (1-2*u)) := rfl

theorem integral_profile {T : Type} [Fintype T] (W : T → ℝ → ℝ)
    (hc : ∀ i, Continuous (W i)) (hq : ∀ i, ConcaveOn ℝ (Icc (-1 : ℝ) 1) (W i))
    {f : (T → Multi.Rotor) → ℝ} (hf : Continuous f) :
    (∫ ω, f ω ∂Multi.productLaw (fun i => profile (hc i) (hq i))) =
      ∫ ω, f ω * Real.exp (∑ i, W i (1-2*(ω i).1.val)) ∂Multi.productLaw (fun _ => flat) := by
  simp_rw [Real.exp_sum]
  refine Needle.integral_productLaw_mul (fun _ => flat) (fun i => profile (hc i) (hq i))
    (fun i u => Real.exp (W i (1-2*u.val))) ?_ (fun _ _ => (Real.exp_pos _).le) ?_ hf
  · exact fun i => ((hc i).comp (continuous_const.sub
      (continuous_const.mul continuous_subtypeVal))).rexp
  · intro i u
    rw [profile_apply, flat_apply, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Three
end
