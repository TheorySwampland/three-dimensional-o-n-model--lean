module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free.Tuple

/-! Sum over all four external labels of the constant magnetic window,
including coincident endpoints. Use the difference-layer functional
chosen once for each tuple of endpoints for all observables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Bridge (fourPoint)
open Bridge.Orientation (four)

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {R : ℕ}

variable (β) in
structure Family (Λ : Finset Site) (R : ℕ) where
  site : Site → ↥Λ
  atBox : ∀ x ∈ box R, (site x).val = x
  reading : Site → Site → Site → Site → (Sample → ℝ) →ₗ[ℝ] ℝ
  law : ∀ a b c d, Graph.Pairing (graph β Λ) (location Λ)
    (site a) (site b) (site c) (site d) (reading a b c d)

theorem exists_family (hΛ : box R ⊆ Λ) : Nonempty (Family β Λ R) := by
  have hz : (0 : Site) ∈ Λ := hΛ (by rw [Critical.mem_box_norm,norm_zero]; positivity)
  let f := Bridge.Arm.retract hz
  choose W hW using fun a b c d => Graph.exists_pairing (graph β Λ)
    (location Λ) (f a) (f b) (f c) (f d)
  exact ⟨⟨f, fun _ hx => Bridge.Arm.retract_val hz (hΛ hx), W,hW⟩⟩

def fourSum (R : ℕ) (F : Site → Site → Site → Site → ℝ) : ℝ :=
  ∑ a ∈ box R, ∑ c ∈ box R, ∑ b ∈ box R, ∑ d ∈ box R, F a b c d

theorem fourSum_mono {F G : Site → Site → Site → Site → ℝ}
    (h : ∀ a ∈ box R, ∀ b ∈ box R, ∀ c ∈ box R, ∀ d ∈ box R,
      F a b c d ≤ G a b c d) : fourSum R F ≤ fourSum R G :=
  Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun c hc =>
    Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun d hd => h a ha b hb c hc d hd

theorem fourSum_const (R : ℕ) (C : ℝ) :
    fourSum R (fun _ _ _ _ => C) = (box R).card ^ 4 * C := by
  simp only [fourSum,Finset.sum_const,nsmul_eq_mul]
  ring

theorem fourSum_square (R : ℕ) (F : Site → Site → ℝ) :
    fourSum R (fun a b c d => F a c * F b d) = (∑ a ∈ box R, ∑ c ∈ box R, F a c)^2 := by
  rw [fourSum,sq]
  simp only [← Finset.mul_sum,← Finset.sum_mul]

variable (f : Family β Λ R)

def Family.window (ν : ProbabilityMeasure (SpinConfiguration 2)) : (Sample → ℝ) →ₗ[ℝ] ℝ :=
  (Charge.variance ν R ^ 2)⁻¹ •
    (∑ a ∈ box R, ∑ c ∈ box R, ∑ b ∈ box R, ∑ d ∈ box R, f.reading a b c d)

theorem Family.window_apply (ν : ProbabilityMeasure (SpinConfiguration 2)) (F : Sample → ℝ) :
    f.window ν F = fourSum R (fun a b c d => f.reading a b c d F) / Charge.variance ν R ^ 2 := by
  simp only [window,LinearMap.smul_apply,smul_eq_mul,LinearMap.sum_apply,fourSum,div_eq_inv_mul]

theorem Family.mono (ν : ProbabilityMeasure (SpinConfiguration 2)) : Monotone (f.window ν) := by
  intro F G h
  rw [window_apply,window_apply]
  exact div_le_div_of_nonneg_right (fourSum_mono fun a _ b _ c _ d _ =>
    (f.law a b c d).mono h) (sq_nonneg _)

theorem Family.total (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    f.window ν 1 = eventMass β ν R Λ := by
  rw [window_apply,eventMass,fourSum]
  apply congrArg (fun t : ℝ => t / Charge.variance ν R ^ 2)
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc =>
    Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun d hd => ?_
  rw [(f.law a b c d).total,event_eq,f.atBox _ ha,f.atBox _ hb,f.atBox _ hc,f.atBox _ hd]

theorem Family.raw_eq (x : Site) (hx : x ∈ box R) :
    (∑ a ∈ box R, ∑ c ∈ box R,
      Graph.coefficient (graph β Λ) (four (f.site a) (f.site c) (f.site x) (f.site x))) =
      rawFusion (XY.freeLaw β Λ) R x := by
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun c hc => ?_
  rw [four_eq, f.atBox _ ha,f.atBox _ hc,f.atBox _ hx]

theorem Family.point (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Site) (hx : x ∈ box R) :
    rawFusion (XY.freeLaw β Λ) R x ^ 2 / Charge.variance ν R ^ 2 ≤
      12 * f.window ν (visit x) ∧ f.window ν (visit x) ≤
        rawFusion (XY.freeLaw β Λ) R x ^ 2 / Charge.variance ν R ^ 2 := by
  have he : location Λ (f.site x) = x := f.atBox x hx
  rw [← f.raw_eq x hx,← fourSum_square,window_apply,← mul_div_assoc]
  constructor
  · refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h (a b c d : Site) := ((f.law a b c d).point (f.site x)).1
    simp only [he] at h
    simp only [fourSum, Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h _ _ _ _
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply fourSum_mono
    intro a _ b _ c _ d _
    have h := ((f.law a b c d).point (f.site x)).2
    rw [he] at h
    exact h.trans (half_le_self (mul_nonneg (coefficient_nonneg _) (coefficient_nonneg _)))

theorem Family.lower (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    markedMass β ν R Λ ≤ 12 * f.window ν (count (box R)) := by
  rw [markedMass,count_eq,map_sum,Finset.sum_div,Finset.mul_sum]
  exact Finset.sum_le_sum fun x hx => (f.point ν x hx).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Free
end
