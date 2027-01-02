module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Plan

/-! Work in physical coordinates when comparing charts of different mesh widths. The same-site separation test is invariant under normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Shield.Layer (Issue Sensor Spot)
open Shield.Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {m n ℓ N M R i j v w : ℕ} {L : Layout m}
    {o z : Space} {a b : ℝ} {x y : L.Index} {p : Site}

variable {u : MeshScale m} {σ : Sensor L}
    {g : Scene L ℓ N v R o σ} {G : Scene L ℓ M w R z σ}
    {r : Issue L n → Prop} {d k : ℕ}
    {s : Query L n ℓ N v R o} {S : Query L n ℓ M w R z}

namespace MeshScale

def separated (u : MeshScale m) (R : ℕ) (e f : Issue L n) :=
  40*R*(u.side (L.level (source e)) + u.side (L.level (source f))) <
    dist (u.center L (source e)) (u.center L (source f))

theorem apart_iff (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (r : Issue L n → Prop) (s t : Query L n ℓ N v R o) :
    (g.mesh r).apart s t ↔ u.separated R s.val t.val := by
  change (40*R*(size m ℓ N (L.level (source s.val)) + size m ℓ N (L.level (source t.val))) <
    dist (point L ℓ N (source s.val)) (point L ℓ N (source t.val))) ↔ _
  rw [separated,u.distance ℓ N,← u.ratio ℓ N (L.level (source s.val)),
    ← u.ratio ℓ N (L.level (source t.val)),← mul_add,mul_left_comm (40*(R:ℝ)),
    mul_lt_mul_iff_right₀ (u.positive _)]

theorem confined (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (s : Query L n ℓ N v R o) :
    dist (u.side N • o) (u.center L (source s.val)) ≤ u.side N * reach v R := by
  rw [u.offset ℓ N]
  exact mul_le_mul_of_nonneg_left (g.covered s.property) (u.positive _).le

theorem size_le (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (s : Query L n ℓ N v R o) : u.side (L.level (source s.val)) ≤ u.side N := by
  rw [← u.ratio ℓ N (L.level (source s.val))]
  exact mul_le_of_le_one_right (u.positive _).le (g.small s.property.1)

theorem size_iff (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (r : Issue L n → Prop) (s : Query L n ℓ N v R o) (h : ℝ) :
    (g.mesh r).side s ≤ h ↔ u.side (L.level (source s.val)) ≤ h*u.side N := by
  rw [← u.ratio ℓ N (L.level (source s.val)),mul_comm h,mul_le_mul_iff_right₀ (u.positive _)]
  rfl

theorem near_iff (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (r : Issue L n → Prop) (s : Query L n ℓ N v R o) (h : ℝ) :
    dist o ((g.mesh r).center s) ≤ h ↔
      dist (u.side N • o) (u.center L (source s.val)) ≤ h*u.side N := by
  rw [u.offset ℓ N,mul_comm h,mul_le_mul_iff_right₀ (u.positive _)]
  rfl

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
