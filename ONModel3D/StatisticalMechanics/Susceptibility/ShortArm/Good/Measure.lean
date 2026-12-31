module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Input
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic.Linarith

/-! A fixed record of exterior bonds need not have positive mass.
Pass both inequalities through the exterior average before normalizing. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Good

open Cut
open ExternalField (Profile axial)
open ShortArm.Flag (Bond)
open PhaseDiagram.Decay.Radial (rad)
open LayerBridge.Capacity (mean_neg)
open MeasureTheory (integral_neg)

variable {N : ℕ+} {β h g ε : ℝ} {a j : Fin N} {r R : ℕ} {z : Site}
  {Λ : Finset Site} {w : Profile N} {D : Finset Bond}

/-- A uniform estimate for the wired means controls both sides of the
unnormalized integral with an arbitrary exterior factor. -/
theorem free (hf : Free β a j h) (hi : cube z r ⊆ Λ)
    (ha : ∀ x, w x a = 0) (hw : ∀ x ∈ cube z r, w x = axial j h x)
    (hD : D ⊆ outer Λ (cube z r)) {ψ : Pattern N Λ → ℝ} (hψ : Factor a (cube z r) ψ)
    {F : Pattern N (box r) → ℝ} (hF : Continuous F)
    (hm : ∀ (K : Type) [Fintype K] (v : Profile N) (J : K → ↥(box r) → ℝ),
      Wire.Data β a j h r v J → |LeeYang.mean (Wire.action β a (box r) v J) F - g| ≤ ε) :
    let B := outer Λ (cube z r)
    let m := mass β a Λ w B D ψ
    |mass β a Λ w B D (fun σ => ψ σ * F (take hi σ)) - g * m| ≤ ε * m := by
  have hh := hf Λ z r hi w ha hw D hD ψ hψ
  have hu := hh F (ε + g) hF fun K _ v J hv =>
    sub_le_iff_le_add.mp (abs_le.mp (hm K v J hv)).2
  have hl := hh (fun η => -F η) (ε - g) hF.fun_neg fun K _ v J hv => by
    rw [mean_neg]
    linarith only [(abs_le.mp (hm K v J hv)).1]
  simp only [mass, mul_neg, neg_mul, integral_neg] at hl
  dsimp only [mass] at hu ⊢
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

/-- With no contacts the exchange factor is exactly one. The same
exterior weight works for all nonnegative tests in the inner box. -/
theorem exchange (he : Exchange β a) (hR : r < R) (ha : ∀ x, rad x < R → w x a = 0)
    (hD : D ⊆ outer (box R) (box r)) (hc : contacts R r D = 0) :
    ∃ ψ : Pattern N (box R) → ℝ, Factor a (box r) ψ ∧
      ∀ F : Pattern N (box R) → ℝ, Continuous F → Inside (box r) F → (∀ σ, 0 ≤ F σ) →
        let B := outer (box R) (box r)
        mass β a (box R) w B D F =
          mass β a (box R) (strip a w) B D (fun σ => ψ σ * F σ) := by
  obtain ⟨ψ,hψ,h⟩ := he R r hR w ha D hD
  refine ⟨ψ,hψ,fun F hF hi hn => ?_⟩
  have heq := h F hF hi hn
  simp only [hc, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] at heq
  exact le_antisymm heq.1 heq.2

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Good
