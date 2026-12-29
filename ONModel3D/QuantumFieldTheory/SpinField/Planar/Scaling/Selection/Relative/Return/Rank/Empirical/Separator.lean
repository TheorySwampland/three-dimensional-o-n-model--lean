module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Cut.Geometry
import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Graph
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Agent

/-! The full middle wall separates the free graph of the annular
collar even when additional reported spins are pinned. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites)
open Equator.Window.Bridge (Split)

def inside (Ω : Finset Site) (o : Site) (r : ℕ) : Finset ↥Ω :=
  Finset.univ.filter fun i => dist i.val o < r

@[simp] theorem mem_inside {Ω : Finset Site} {o : Site} {r : ℕ} {i : ↥Ω} :
    i ∈ inside Ω o r ↔ dist i.val o < r := by
  simp [inside]

private theorem no_jump {x y o : Site} {r : ℕ}
    (h : dist x y ≤ 1) (hx : dist x o < r) (hy : r < dist y o) : False := by
  obtain ⟨a,ha⟩ := Stiffness.Compact.dist_eq_natCast x o
  obtain ⟨b,hb⟩ := Stiffness.Compact.dist_eq_natCast y o
  rw [ha] at hx
  rw [hb] at hy
  have ha' : a < r := by exact_mod_cast hx
  have hb' : r < b := by exact_mod_cast hy
  have hgap : a+2 ≤ b := by omega
  have hgap' : (a:ℝ)+2 ≤ b := by exact_mod_cast hgap
  have ht := dist_triangle y x o
  rw [dist_comm y x,ha,hb] at ht
  linarith only [h,ht,hgap']

theorem free_split {β : ℝ} (hβ : 0 ≤ β) {Ω S : Finset Site} {o : Site} {r : ℕ}
    (hS : wall o r ⊆ S) :
    Split (NonGaussian.Bridge.freeGraph hβ Ω) (observedSites Ω S) (inside Ω o r) := by
  intro e
  let g := NonGaussian.Bridge.freeGraph hβ Ω
  let x := g.left e
  let y := g.right e
  change g.coupling e = 0 ∨
    (x ∈ observedSites Ω S ∨ x ∈ inside Ω o r) ∧
      (y ∈ observedSites Ω S ∨ y ∈ inside Ω o r) ∨
    (x ∈ observedSites Ω S ∨ x ∉ inside Ω o r) ∧
      (y ∈ observedSites Ω S ∨ y ∉ inside Ω o r)
  have hd : dist x.val y.val ≤ 1 :=
    Scalar.graph_step (s := Set.univ) (Scalar.graph_adj.mpr ⟨e.val,Set.mem_univ _,Or.inl ⟨rfl,rfl⟩⟩)
  have pin (i : ↥Ω) (hi : dist i.val o = r) : i ∈ observedSites Ω S :=
    (mem_observedSites Ω S i).mpr (hS (mem_wall.mpr hi))
  by_cases hx : dist x.val o < r
  · refine Or.inr (Or.inl ⟨Or.inr (mem_inside.mpr hx),?_⟩)
    rcases lt_trichotomy (dist y.val o) r with hy|hy|hy
    · exact Or.inr (mem_inside.mpr hy)
    · exact Or.inl (pin y hy)
    exact (no_jump hd hx hy).elim
  · by_cases hy : dist y.val o < r
    · refine Or.inr (Or.inl ⟨?_,Or.inr (mem_inside.mpr hy)⟩)
      rcases eq_or_lt_of_le (le_of_not_gt hx) with he|he
      · exact Or.inl (pin x he.symm)
      exact (no_jump ((dist_comm _ _).le.trans hd) hy he).elim
    exact Or.inr (Or.inr ⟨Or.inr (fun h => hx (mem_inside.mp h)),
      Or.inr (fun h => hy (mem_inside.mp h))⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
