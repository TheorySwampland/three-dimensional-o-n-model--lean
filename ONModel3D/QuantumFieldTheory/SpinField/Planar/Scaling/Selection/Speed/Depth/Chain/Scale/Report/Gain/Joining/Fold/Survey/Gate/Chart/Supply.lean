module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Read
import Mathlib.Tactic.Linarith

/-! A bounded physical cell location already forces the corresponding node to be present. Use the same territory to find its ancestor at the reporting level. -/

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

namespace Scene

variable (f : Scene L ℓ (h+1) v R (axis 1 a₀) σ)

include f

theorem present (hl : l ≤ h) (b : Site)
    (hb : dist (axis 1 a₀) (centerAt m ℓ (h+1) (l+1) b) ≤ v) :
    (l,b) ∈ L.nodes := by
  have hh : dist (axis 1 a₀) (centerAt m ℓ (h+1) (l+1) b) ≤ reach v R :=
    hb.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  obtain ⟨i,hi,he⟩ := f.slot (Nat.succ_le_succ hl) hh
  cases i with
  | inl i => exact (Nat.succ_ne_zero _ hi.symm).elim
  | inr i =>
    have he' : i.val = (l,b) := Prod.ext (Nat.succ.inj hi) he
    exact he' ▸ i.property

theorem present_all (b : Site) (hb : b ∈ Trace.window v a₀) : (h,b) ∈ L.nodes := by
  apply f.present le_rfl
  rw [centerAt,size_self,axis_dist zero_lt_one,one_mul,dist_comm]
  exact mem_move_box.mp hb

theorem under (hl : l ≤ h) (he : e ≤ v)
    (hp : ∀ b ∈ T, dist (axis 1 a₀) (centerAt m ℓ (h+1) (l+1) b) + 1/2 ≤ e) :
    Raw.Gate.Under L l h T (Trace.window e a₀) := by
  intro b hb hj
  let i : L.Index := Sum.inr ⟨(l,b),hj⟩
  have ht : dist (axis 1 a₀) (point L ℓ (h+1) i) + 1/2 ≤ e := hp b hb
  have hh : dist (axis 1 a₀) (point L ℓ (h+1) i) ≤ reach v R := by
    unfold reach
    linarith only [ht,Nat.cast_le (α := ℝ) |>.mpr he,Nat.cast_nonneg (α := ℝ) R]
  obtain ⟨j,hj',hj⟩ := f.above (j := i) le_rfl (Nat.succ_le_succ hl) hh
  have hd := below_near (ℓ := ℓ) (N := h+1) f.regular hj
  rw [hj',size_self,dist_comm] at hd
  have hv : L.slot j ∈ Trace.window e a₀ := (in_window (ℓ := ℓ) hj').mpr
    (by linarith only [ht,hd,dist_triangle (axis 1 a₀) (point L ℓ (h+1) i) (point L ℓ (h+1) j)])
  refine ⟨L.slot j,hv,f.present_all _ (windows he hv),?_⟩
  rw [← show j = .inr ⟨(h,L.slot j),f.present_all _ (windows he hv)⟩ from
    L.slot_unique hj' rfl]
  exact hj

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
