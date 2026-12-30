module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Status
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dual estimates for one adaptive step. A close
report uses the diagonal estimate. A full box uses the observed
error on each side, all with the original conditional marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function MeasureTheory ProbabilityTheory
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root.Probe (single_block bulk_block)
open Frontier (Bounded Reads Compare Cross)
open scoped Classical ProbabilityTheory

variable {T Ω : Type} [MeasurableSpace Ω] {s : State T} {i : T}
    {θ A B : ℝ} {W : State T → ℝ} {μ ν : Measure Ω} {f g : Ω → ℝ}
    {P Q : Kernel Ω Ω}

def gap (μ ν : Measure Ω) (f g : Ω → ℝ) : ℝ :=
  (∫ x, f x ∂μ) - ∫ y, g y ∂ν

def Quiet (μ ν : Measure Ω) (θ : ℝ) (Q : Kernel Ω Ω) : Prop :=
  ∃ same : Ω → Ω → Prop, (∀ x y, same x y → Q x = Q y) ∧
    ∀ d : ℝ, 0 ≤ d → ∀ t, Test t d → (∀ x y, same x y → t x = t y) →
      gap μ ν t t ≤ d * (2*θ)

structure Reveal (μ ν : Measure Ω) (P Q : Kernel Ω Ω) : Prop where
  first : P ∘ₘ μ = μ
  second : Q ∘ₘ ν = ν

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsMarkovKernel P] [IsMarkovKernel Q]

private theorem average (hf : Test f A) (hp : P ∘ₘ μ = μ) :
    (∫ x, ∫ y, f y ∂P x ∂μ) = ∫ y, f y ∂μ := by
  have ht := Kernel.integral_comp (a := ()) (κ := Kernel.const Unit μ) (η := P)
    (hf.integrable _)
  simpa only [Kernel.comp_const,Kernel.const_apply,hp] using ht.symm

theorem Control.one_step (h : Control θ W) (hi : s i = .fresh)
    (hr : Reveal μ ν P Q) (hq : Quiet μ ν θ Q) (hf : Test f A) (hg : Test g B)
    (he : ∀ x, gap (P x) (Q x) f g ≤ W (update s i .agree))
    (hu : ∀ x y, gap (P x) (Q y) f g ≤ W (update s i .first)) :
    gap μ ν f g ≤ W s := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨same,hs,hq⟩ := hq
  unfold gap
  rw [← average hf hr.first,← average hg hr.second]
  have hd := sub_nonneg.mpr (h.first _ _ hi)
  refine le_trans (single_block (same := same) (hf.averaged P) (hg.averaged Q)
    hd he ?_ ?_ (hq _ hd)) (h.single _ _ hi)
  · intro x y
    exact (hu x y).trans_eq (by ring)
  intro x y hxy
  rw [hs x y hxy]

theorem Control.box_step (h : Control θ W) (hi : s i = .fresh)
    (hr : Reveal μ ν P Q) {j : Ω → ℝ} (hj : Bounded j)
    (hp : θ/2 ≤ (∫ x, j x ∂μ) + ∫ y, j y ∂ν)
    (hf : Test f A) (hg : Test g B)
    (he : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν,
      gap (P x) (Q y) f g ≤ W (update s i .second) ∧
      (j x ≠ 0 ∨ j y ≠ 0 → gap (P x) (Q y) f g ≤ W (update s i .hit))) :
    gap μ ν f g ≤ W s := by
  let a := W (update s i .second)
  let b := W (update s i .hit)
  have hd : 0 ≤ a-b := sub_nonneg.mpr (h.second _ _ hi)
  have ht : Test j 1 := ⟨hj.measurable,fun z =>
    (abs_of_nonneg (hj.lower z)).trans_le (hj.upper z)⟩
  have hh : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, gap (P x) (Q y) f g ≤ a -
      ((a-b)/2) * (j x + j y) := by
    filter_upwards [he] with x hx
    filter_upwards [hx] with y hy
    by_cases h₀ : j x ≠ 0 ∨ j y ≠ 0
    · refine (hy.2 h₀).trans ?_
      change b ≤ _
      have hu : j x + j y ≤ 2 := by linarith only [hj.upper x,hj.upper y]
      linarith only [mul_le_mul_of_nonneg_left hu hd]
    have h₀ := not_or.mp h₀
    have h₀ : j x = 0 ∧ j y = 0 := ⟨not_not.mp h₀.1,not_not.mp h₀.2⟩
    rw [h₀.1,h₀.2,add_zero,mul_zero,sub_zero]
    exact hy.1
  unfold gap
  rw [← average hf hr.first,← average hg hr.second]
  refine (bulk_block (C := a) (D := (a-b)/2) (hf.averaged P) (hg.averaged Q) ht hh).trans ?_
  refine le_trans ?_ (h.bulk _ _ hi)
  change a - _ ≤ a - (a-b)*(θ/4)
  linarith only [mul_le_mul_of_nonneg_left hp hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
