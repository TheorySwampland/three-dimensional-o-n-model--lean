module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Trim.Free

/-! The charge cost is the product of two ordinary one-point readings:
one in a free box and one outside a detached box. The middle sample
uses only the free punctured law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Trim

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (crossing mem_crossing crossing_disjoint crossing_ends box_subset)
open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Gap (punctured)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Wall (Observable vacuum)
open Delete.Source (density density_nonneg free far)

variable {t L : ℕ}

structure Support (p : Wall.Pair) (t L : ℕ) : Prop where
  positive : 1 ≤ t
  wide : 4*t ≤ L
  near : DependsOn p.X (box (4*t / 2) : Set Site)
  remote : DependsOn p.Y (far (4*L))

def cost (p : Wall.Pair) (t L : ℕ) :=
  (∫ σ, p.X σ ∂free (4*t)) * ∫ σ, density (4*L) σ * p.Y σ ∂vacuum

theorem cost_nonneg (p : Wall.Pair) (t L : ℕ) : 0 ≤ cost p t L :=
  mul_nonneg (integral_nonneg p.near_nonneg)
    (integral_nonneg fun σ => mul_nonneg (density_nonneg _ σ) (p.far_nonneg σ))

theorem charge (ht : Current.BoundedTwist) :
    ∃ C > (0 : ℝ), ∀ {p : Wall.Pair} {t L : ℕ}, Support p t L → ∀ H : Observable,
      DependsOn H (region t L : Set Site) → (∀ σ, 0 ≤ H σ) →
      (∫ σ, p.source σ * H σ ∂vacuum) ≤
        C * cost p t L * ∫ σ, H σ ∂(punctured t (4*L)).toMeasure := by
  obtain ⟨D,hD,hdel⟩ := Delete.Source.joint ht
  obtain ⟨E,hE,hfree⟩ := free_bound ht
  refine ⟨D * D * E, by positivity, ?_⟩
  intro p t L h H hd hn
  have ht := h.positive
  have hL := h.wide
  have hfar : far (4*L) ⊆ far (4*t) := by
    intro x hx
    exact le_trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega : 4*t ≤ 4*L)) (by norm_num : (0 : ℝ) ≤ 3)) hx
  have h₁ : DependsOn (H * p.Y) (far (4*t)) := fun _ _ he =>
    congrArg₂ (· * ·) (hd.mono inner he) (h.remote.mono hfar he)
  have h₂ : DependsOn (density (4*t) * H) (box (4*L / 2) : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (factor_inside ht hL he) (hd.mono (Finset.coe_subset.mpr outer) he)
  have hi := hdel (by omega : 4 ≤ 4*t) p.X (H * p.Y) h.near h₁ p.near_nonneg
    (fun σ => mul_nonneg (hn σ) (p.far_nonneg σ))
  have ho := hdel (by omega : 4 ≤ 4*L) (density (4*t) * H) p.Y h₂ h.remote
    (fun σ => mul_nonneg (density_nonneg _ σ) (hn σ)) p.far_nonneg
  have hf := hfree ht hL H hd hn
  have hn₁ : 0 ≤ ∫ σ, p.X σ ∂free (4*t) := integral_nonneg p.near_nonneg
  have hn₂ : 0 ≤ ∫ σ, density (4*L) σ * p.Y σ ∂vacuum := integral_nonneg (fun σ =>
    mul_nonneg (density_nonneg (4*L) σ) (p.far_nonneg σ))
  simp only [ContinuousMap.mul_apply, ← mul_assoc] at hi ho
  simp_rw [Wall.Pair.source, mul_right_comm (p.X _) (p.Y _) (H _)]
  refine hi.trans ((mul_le_mul_of_nonneg_left (ho.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hD.le) hn₂))
      (mul_nonneg hD.le hn₁)).trans_eq ?_)
  unfold cost
  ring

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
