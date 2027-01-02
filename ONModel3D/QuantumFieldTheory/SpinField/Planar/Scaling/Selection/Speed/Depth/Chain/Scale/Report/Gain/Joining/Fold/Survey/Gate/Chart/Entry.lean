module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Book
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Halo

/-! Express the entries of a local archive directly in physical coordinates. The chart changes only its upper cutoff, never the center or charge radius of a task. -/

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

open March (Band Zone Visit)
open Mesh (capacity)
open Ledger (Stamp)
open Shield.Tree (expense)
open Raw.Gate (list warning registered)
open Frontier (Layout Batch)
variable {α δ β : ℝ} {m₀ : ℕ}

namespace MeshScale

def ball (u : MeshScale m) (R : ℕ) (r : Issue L n → Prop) (e : Issue L n) :=
  (3*(ranks n R:ℝ)-rankOf R r e) * (5000*R*u.side (L.level (source e)))

theorem ball_eq (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (r : Issue L n → Prop) (s : Query L n ℓ N v R o) :
    u.side N * (g.mesh r).radius s = u.ball R r s.val := by
  change u.side N * ((3*(ranks n R:ℝ)-rankOf R r s.val) *
    (5000*R*size m ℓ N (L.level (source s.val)))) = _
  rw [ball,mul_left_comm,mul_left_comm (u.side N),u.ratio]

theorem ball_le (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (r : Issue L n → Prop) (s : Query L n ℓ N v R o) (m₀ : ℕ) :
    u.ball R r s.val ≤ span R (ranks n R) m₀ * u.side N := by
  rw [← u.ball_eq g r s,mul_comm _ (u.side N)]
  have hp := g.payment r m₀ s s.property.1
  rw [size_self,mul_one] at hp
  exact mul_le_mul_of_nonneg_left hp (u.positive _).le

theorem entry_iff (u : MeshScale m) (g : Scene L ℓ N v R o σ)
    (r : Issue L n → Prop) (s : Query L n ℓ N v R o) (m₀ : ℕ) (h : ℝ) (x : L.Index) :
    x ∈ g.entry r m₀ h s ↔
      1/span R (ranks n R) m₀ * u.ball R r s.val ≤ u.side (L.level x) ∧
      u.side (L.level x) ≤ h * u.side N ∧
      dist (u.center L (source s.val)) (u.center L x) ≤
        60*u.ball R r s.val + u.side (L.level x) := by
  rw [Scene.entry,Archive.mem_stem]
  change (1/span R (ranks n R) m₀ * (g.mesh r).radius s ≤ size m ℓ N (L.level x) ∧
      size m ℓ N (L.level x) ≤ h ∧
      dist (point L ℓ N (source s.val)) (point L ℓ N x) ≤
        60*(g.mesh r).radius s + size m ℓ N (L.level x)) ↔ _
  rw [← u.ball_eq g r s,← u.ratio ℓ N (L.level x),u.distance ℓ N,
    mul_left_comm (1/span R (ranks n R) m₀),mul_comm h,mul_left_comm (60:ℝ),← mul_add]
  simp only [mul_le_mul_iff_right₀ (u.positive _)]

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
