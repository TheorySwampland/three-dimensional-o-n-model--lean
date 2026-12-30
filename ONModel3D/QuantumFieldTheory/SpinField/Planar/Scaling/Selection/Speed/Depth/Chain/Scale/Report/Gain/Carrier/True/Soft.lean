module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Wide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact sums of translation differences whose potentials have moments
of order one. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- The translation difference by one cell of width S in the direction j. -/
@[expose] def nabla (S : ℕ) (j : Fin 3) (X : Ω → ℝ) (σ : Ω) : ℝ :=
  X (StatisticalMechanics.shift (jump S j) σ) - X σ

/-- A sum of translation differences of local functions with the moments C. -/
@[expose] def Soft (ν : ProbabilityMeasure Ω) (S R : ℕ) (C : ℕ → ℝ) (F : Ω → ℝ) : Prop :=
  ∃ D : Fin 3 → Ω → ℝ, (∀ j, Supported R (D j) ∧ Tame ν.toMeasure C (D j)) ∧
    ∀ σ, F σ = ∑ j, nabla S j (D j) σ

variable {ν : ProbabilityMeasure Ω} {S R : ℕ} {C C' : ℕ → ℝ} {F F' X Y : Ω → ℝ}

theorem nabla_add (j : Fin 3) (X Y : Ω → ℝ) (σ : Ω) :
    nabla S j (fun σ => X σ + Y σ) σ = nabla S j X σ + nabla S j Y σ := by unfold nabla; ring

theorem nabla_mul (j : Fin 3) (a : ℝ) (X : Ω → ℝ) (σ : Ω) :
    nabla S j (fun σ => a*X σ) σ = a*nabla S j X σ := by unfold nabla; ring

theorem nabla_sum {I : Type*} (s : Finset I) (j : Fin 3) (X : I → Ω → ℝ) (σ : Ω) :
    nabla S j (fun σ => ∑ i ∈ s, X i σ) σ = ∑ i ∈ s, nabla S j (X i) σ := (sum_sub_distrib _ _).symm

theorem nabla_comm (i j : Fin 3) (X : Ω → ℝ) (σ : Ω) :
    nabla S i (nabla S j X) σ = nabla S j (nabla S i X) σ := by
  unfold nabla
  rw [Stiffness.Stem.shift_shift,Stiffness.Stem.shift_shift,add_comm (jump S i)]
  ring

namespace Soft

theorem mono {R' : ℕ} (h : Soft ν S R C F) (hR : R ≤ R') (hC : ∀ k, 1 ≤ k → C k ≤ C' k) :
    Soft ν S R' C' F := by
  obtain ⟨D,hD,he⟩ := h
  exact ⟨D,fun j => ⟨(hD j).1.mono hR,(hD j).2.mono hC⟩,he⟩

theorem congr (h : Soft ν S R C F) (he : ∀ σ, F' σ = F σ) : Soft ν S R C F' := by
  obtain ⟨D,hD,h₁⟩ := h
  exact ⟨D,hD,fun σ => (he σ).trans (h₁ σ)⟩

theorem add (h : Soft ν S R C F) (h' : Soft ν S R C' F') :
    Soft ν S R (fun k => C k + C' k) fun σ => F σ + F' σ := by
  obtain ⟨D,hD,he⟩ := h
  obtain ⟨D',hD',he'⟩ := h'
  refine ⟨fun j σ => D j σ + D' j σ,fun j => ⟨(hD j).1.add (hD' j).1,(hD j).2.add (hD' j).2⟩,fun σ => ?_⟩
  simp only [nabla_add,sum_add_distrib]
  rw [he,he']

theorem mul (h : Soft ν S R C F) (a : ℝ) : Soft ν S R (fun k => |a| * C k) fun σ => a*F σ := by
  obtain ⟨D,hD,he⟩ := h
  refine ⟨fun j σ => a*D j σ,fun j => ⟨(hD j).1.mul a,(hD j).2.mul a⟩,fun σ => ?_⟩
  simp only [nabla_mul,← mul_sum]
  rw [he]

theorem neg (h : Soft ν S R C F) : Soft ν S R C fun σ => -F σ := by
  simpa only [neg_one_mul,abs_neg,abs_one,one_mul] using h.mul (-1)

theorem sub (h : Soft ν S R C F) (h' : Soft ν S R C' F') :
    Soft ν S R (fun k => C k + C' k) fun σ => F σ - F' σ := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem sum {I : Type*} (s : Finset I) {w : I → ℝ} {F : I → Ω → ℝ} {W : ℝ} (hC : ∀ k, 0 ≤ C k)
    (hW : ∑ i ∈ s, |w i| ≤ W) (h : ∀ i ∈ s, Soft ν S R C (F i)) :
    Soft ν S R (fun k => W*C k) fun σ => ∑ i ∈ s, w i*F i σ := by
  choose! D hD he using h
  refine ⟨fun j σ => ∑ i ∈ s, w i*D i j σ,fun j => ⟨Supported.sum s fun i hi => ((hD i hi j).1).mul _,
    Tame.sum s hC hW fun i hi => (hD i hi j).2⟩,fun σ => ?_⟩
  simp only [nabla_sum,nabla_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [he i hi,mul_sum]

/-- One translation difference of a tame function. -/
theorem one (hX : Supported R X) (ht : Tame ν.toMeasure C X) (hC : ∀ k, 0 ≤ C k) (j : Fin 3) :
    Soft ν S R C (nabla S j X) := by
  refine ⟨fun i => if i = j then X else fun _ => 0,fun i => ?_,fun σ => ?_⟩
  · dsimp only
    split_ifs
    · exact ⟨hX,ht⟩
    · exact ⟨Supported.zero R,Tame.zero hC⟩
  · have h (i : Fin 3) : nabla S i (if i = j then X else fun _ => 0) σ =
        if i = j then nabla S j X σ else 0 := by
      by_cases hi : i = j
      · subst i
        simp
      · simp [hi,nabla]
    simp only [h,sum_ite_eq',mem_univ,ite_true]

end Soft

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
