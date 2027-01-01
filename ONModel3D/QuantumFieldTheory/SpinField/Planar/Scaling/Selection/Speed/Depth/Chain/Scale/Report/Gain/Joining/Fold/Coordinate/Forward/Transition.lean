module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Step

import Mathlib.Tactic.Ring

/-! On every interior edge the two cylinder columns use successive evaluations of one row-coordinate curve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Window
open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {l : Filter ℕ} {n : ℕ → ℕ} {w J : ℕ → ℝ} {D D' : Detector A X}
    {u : ℕ → ℤ → Row B X} {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {a : ℕ → ℝ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}


theorem transition (h : Label.Exact l n (Row.base Z₀ u D') r)
    (hr : Compare.Response l n (Row.base Z₀ u D') B.mass (B.cylinders.operator D) r) :
    ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ n s → (i+1).natAbs ≤ n s →
      ((u s i).forward D').comp (direction r (fun _ => i) s) =
        direction r (fun _ => i+1) s := by
  filter_upwards [h] with s hs i hi hi'
  have hz (j : ℤ) : layer (r s) j 0 = 0 := by
    apply ContinuousMultilinearMap.ext
    intro v
    rw [layer_apply,hr.zero]
    rfl
  have hpair : Orbit.pair (layer (r s)) i = adjacent (r s) i := by
    funext k
    apply ContinuousMultilinearMap.ext
    intro _
    rfl
  refine transport (L := (u s i).posterior (Z₀ s i).law) (u := (Z₀ s (i+1)).law)
    ((u s i).forward_zero D') hz i ?_
  intro k v
  rw [hpair]
  exact hs _ hi hi' k v

theorem two_columns {a : ℕ → ℝ} (h : Label.Exact l n (Row.base Z₀ u D') r)
    (hr : Compare.Response l n (Row.base Z₀ u D') B.mass (B.cylinders.operator D) r)
    (ha : PositiveScale l a) (i : Position l a) :
    ∀ᶠ s in l, (i.val s).natAbs ≤ n s → (i.val s+1).natAbs ≤ n s →
      (i.val s+2).natAbs ≤ n s →
      let t := direction r i.val s
      Kernel.functional (layer (r s)) (i.val s) = (u s (i.val s)).terms.comp t ∧
      Kernel.functional (layer (r s)) (i.val s+1) =
        ((u s (i.val s+1)).terms.comp ((u s (i.val s)).forward D')).comp t := by
  filter_upwards [Integrability.edge h hr i,Integrability.edge h hr (i.next ha),transition h hr]
    with s h₁ h₂ ht hi hj hk
  have hk' : (i.val s+1+1).natAbs ≤ n s := by rw [show i.val s+1+1=i.val s+2 by ring]; exact hk
  refine ⟨h₁ hi hj,?_⟩
  rw [comp_assoc]
  have hh : ((u s (i.val s)).forward D').comp (direction r i.val s) =
      direction r (i.next ha).val s := ht _ hi hj
  rw [hh]
  exact h₂ hj hk'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
