module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Depth
import Mathlib.Tactic.NormNum

/-! Express the margin needed for the ancestor test in physical coordinates and recover the original node through the same growth map. -/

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

open Shield.Layer (Below)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)

variable {h e l : ℕ} {a₀ b₀ : Site} {T : Finset Site}

namespace MeshScale

theorem axis_dist_at (u : MeshScale m) (ℓ N i : ℕ) (z x : Site) :
    dist (axis (u.side N) z) (axis (u.side i) x) =
      u.side N * dist (axis 1 z) (centerAt m ℓ N i x) := by
  have h := dist_smul₀ (u.side N) (axis 1 z) (centerAt m ℓ N i x)
  rw [centerAt,axis_eq,axis_eq,u.ratio,mul_one,Real.norm_of_nonneg (u.positive _).le] at h
  exact h

theorem inner (u : MeshScale m) (ℓ h l : ℕ) (z x : Site)
    (hh : dist (axis (u.side (h+1)) z) (axis (u.side (l+1)) x) + u.side (h+1)/2 ≤
      e * u.side (h+1)) :
    dist (axis 1 z) (centerAt m ℓ (h+1) (l+1) x) + 1/2 ≤ e := by
  rw [u.axis_dist_at ℓ,mul_comm (e:ℝ)] at hh
  apply (mul_le_mul_iff_right₀ (u.positive (h+1))).mp
  rw [mul_add,mul_one_div]
  exact hh

theorem present (u : MeshScale m) {σ : Sensor (L.grow (k+1))}
    (f : Scene (L.grow (k+1)) ℓ (h+1) v R (axis 1 a₀) σ)
    (hl : k+1+l ≤ h)
    (hh : dist (axis (u.side (h+1)) a₀) (axis (u.side (k+1+l+1)) b₀) +
      u.side (h+1)/2 ≤ v * u.side (h+1)) :
    (l,b₀) ∈ L.nodes := by
  refine (L.node_iff _ _ _).mp (f.present hl b₀ ?_)
  exact (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (u.inner ℓ h _ a₀ b₀ hh)

end MeshScale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
