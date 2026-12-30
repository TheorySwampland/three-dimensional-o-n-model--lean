module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Grid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Envelope

/-! Pinned and unpinned samples share one integrable transverse envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision (grid cell rounded rounded_dist measurable_grid measurable_rounded tendsto_rounded)
open Critical.Drop (axial)
open Length.Return (Active)
open Equator.Rigid.Special.Axis.Margin (pinPoint)
open Equator.Rigid.Special.Axis.Reading (event)
open scoped Topology ContDiff

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {u : ℕ → Length.Band}

open Equator.Rigid.Special.Axis.Trace (compact_estimate separation)

theorem envelope (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    (hG : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C)
    {f g : RealTest} (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    ∃ (K : Set (Point 2 × Point 2)) (C : ℝ), IsCompact K ∧ 0 < C ∧
      ∀ᶠ j in atTop, ∀ (b c : Bool) (v : Point 2 × Point 2),
        (event v.1).2 ≠ (event v.2).2 →
        ‖grid (XY.freeState (u j)) (fun _ => z j) (a j) (pinPoint b v.1) (pinPoint c v.2) *
          f (rounded (a j) v.1) * g (rounded (a j) v.2)‖ ≤
        K.indicator (fun v => C * (1 + ‖(event v.1).2 - (event v.2).2‖ ^ (-(3/2:ℝ)))) v := by
  obtain ⟨A,B,hA,hB,hf'⟩ := compact_estimate f hf
  obtain ⟨D,E,hD,hE,hg'⟩ := compact_estimate g hg
  obtain ⟨C,hC,hb⟩ := transverse_grid h hS hG hη hc₀ hC
  refine ⟨A ×ˢ D,C * B * E,hA.prod hD,by positivity,?_⟩
  filter_upwards [hb,Tendsto.eventually_le_const zero_lt_one h.fine] with j hj hsmall b c v hu
  by_cases hu₀ : f (rounded (a j) v.1) = 0 ∨ g (rounded (a j) v.2) = 0
  · have hz : ∀ v : Point 2 × Point 2, 0 ≤ C*B*E *
        (1 + ‖(event v.1).2 - (event v.2).2‖ ^ (-(3/2:ℝ))) := fun _ => by positivity
    rcases hu₀ with hz₁ | hz₂
    · rw [hz₁,mul_zero,zero_mul,norm_zero]
      exact Set.indicator_nonneg (fun x _ => hz x) _
    · rw [hz₂,mul_zero,norm_zero]
      exact Set.indicator_nonneg (fun x _ => hz x) _
  obtain ⟨ha',hb⟩ := hf' _ hsmall _ (not_or.mp hu₀).1
  obtain ⟨hd,he⟩ := hg' _ hsmall _ (not_or.mp hu₀).2
  have hgrid := hj _ _ _ (norm_sub_pos_iff.mpr hu) (separation b c v.1 v.2)
  rw [Set.indicator_of_mem (show v ∈ A ×ˢ D from ⟨ha',hd⟩),Real.norm_eq_abs,abs_mul,abs_mul]
  refine (mul_le_mul (mul_le_mul hgrid hb (abs_nonneg _) (by positivity)) he
    (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab
end
