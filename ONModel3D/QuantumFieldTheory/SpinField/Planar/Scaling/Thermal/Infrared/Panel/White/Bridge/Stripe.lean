module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Across
import Mathlib.Tactic.Linarith

/-! One public grid can be used for both source sets. The power
required of its unobserved endpoint mass is fixed before choosing
the row, the separator, or either query. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

namespace Bridge

open StatisticalMechanics.PhaseDiagram
open Finset

variable {r : ℕ}

def Tested (β : Length.Band) (g : Ramp.Gap 0 r ∅) (N s u : ℝ) (b : ℕ) : Prop :=
  ∃ t : Power.Grid (XY.freeState β) r N,
    1 / g.width ≤ N ^ t.β ∧
    Avoids β (t.law (t.U g ∅)) (t.A (t.U g ∅)) g.P g.Q N b ∧
    ∀ P, P = g.P ∨ P = g.Q →
      Replaces (XY.freeState β) (boxSum (XY.freeState β) r) (Belt.table s g.band)
        (t.law (t.U g ∅)) (t.A (t.U g ∅)) (u^2) P

theorem stripe (ht : Current.BoundedTwist) (d : ℕ) (hd : 1 ≤ d) :
    ∃ b : ℕ, ∀ᶠ N : ℝ in atTop, ∀ (β : Length.Band) (r : ℕ),
      (r:ℝ) * m β ≤ 1 → ∀ s u : ℝ, N⁻¹ ≤ u → u ≤ 1 →
      (∀ g : Ramp.Gap 0 r ∅, g.Q ⊆ Ramp.ball 0 r 2 → u^8 ≤ g.width →
        Tested β g N s u b) →
      Stripe (XY.freeState β) (boxSum (XY.freeState β) r) r s (N^d) u := by
  obtain ⟨b,h⟩ := uniform ht d hd
  refine ⟨b,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N hN hn
  intro β r hm s u hu hu' hw a c ha hc hac L V hl hv
  have hab : a < c := sub_pos.mp ((pow_pos ((inv_pos.mpr hn).trans_le hu) 8).trans_le hac)
  let g : Ramp.Gap 0 r ∅ :=
    ⟨a,c,ha,hab,hc,Ramp.ball 0 r a,Ramp.ball 0 r 2 \ Ramp.ball 0 r c,
      Finset.Subset.refl _,sdiff_disjoint,by simp,by simp⟩
  have hq : g.Q ⊆ Ramp.ball 0 r 2 := sdiff_subset
  obtain ⟨t,hw',ha',ht'⟩ := hw g hq hac
  have he := t.size.exact_radius
  have hr : t.r ≤ r := Nat.cast_le.mp
    ((le_mul_of_one_le_right (Nat.cast_nonneg t.r) t.size.one).trans he.ge)
  have hd := hN β r t.r hm t.size.positive hr (he.trans (mul_comm ..)).le
    (g.inside.trans (Ramp.ball_mono (hab.le.trans hc))) hq _ _ (t.clear g hw') ha'
  exact ⟨hd.exposes g.apart hn hu hu' (ht' _ (.inl rfl)) hl hv,
    hd.symm.exposes g.apart.symm hn hu hu' (ht' _ (.inr rfl)) hv hl⟩

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
