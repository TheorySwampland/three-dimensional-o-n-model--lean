module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Geometry
import ONModel3D.StatisticalMechanics.Stiffness.Walk.Ball
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Lattice boxes add exactly in the maximum norm. Their disjointness
therefore provides the margin needed to cut the smallest box first. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical (mem_box_norm)
open Recovery.Block.Compact.Cut (thick mem_thick)

private theorem box_split {p q : ℕ} {x : Site} (hx : x ∈ box (p+q)) :
    ∃ a ∈ box p, ∃ b ∈ box q, x = a+b := by
  let a : Site := fun i => min (p:ℤ) (max (-(p:ℤ)) (x i))
  have ha : a ∈ box p := by
    rw [Pressure.box_mem_iff]
    intro i
    dsimp only [a]
    omega
  have hb : x-a ∈ box q := by
    rw [Pressure.box_mem_iff]
    intro i
    obtain ⟨h₁,h₂⟩ := (Pressure.box_mem_iff _ _).mp hx i
    change -(q:ℤ) ≤ x i-a i ∧ x i-a i ≤ q
    dsimp only [a]
    omega
  exact ⟨a,ha,x-a,hb,by abel⟩

theorem thick_box (r : ℕ) : thick (box (2*r)) (2*r) = box (4*r) := by
  ext x
  constructor
  · intro hx
    obtain ⟨a,ha,hd⟩ := mem_thick.mp hx
    have ht := dist_triangle x a (0 : Site)
    rw [dist_zero_right,dist_zero_right] at ht
    have ha' := mem_box_norm.mp ha
    apply mem_box_norm.mpr
    push_cast at ha' hd ⊢
    linarith only [ht,ha',hd]
  · intro hx
    have he : 2*r + 2*r = 4*r := by omega
    obtain ⟨a,ha,b,hb,hx'⟩ := box_split (p := 2*r) (q := 2*r) (he.symm ▸ hx)
    refine mem_thick.mpr ⟨a,ha,?_⟩
    have hab : x-a = b := by rw [hx']; abel
    rw [dist_eq_norm,hab]
    exact mem_box_norm.mp hb

private theorem center_gap {o p : Site} {a b : ℕ}
    (h : Disjoint (move o (box a)) (move p (box b))) :
    ((a+b:ℕ):ℝ) < dist o p := by
  apply lt_of_not_ge
  intro hle
  have hp : p-o ∈ box (a+b) :=
    mem_box_norm.mpr (by rwa [← dist_eq_norm,dist_comm])
  obtain ⟨u,hu,v,hv,he⟩ := box_split hp
  have hneg : -v ∈ box b := mem_box_norm.mpr (by rw [norm_neg]; exact mem_box_norm.mp hv)
  have hx : o+u ∈ move o (box a) := (mem_move o u).mpr hu
  have he' : o+u = p + -v := calc
    _ = o+((p-o)-v) := by rw [he]; abel
    _ = _ := by abel
  exact Finset.disjoint_left.mp h hx (he'.symm ▸ (mem_move p (-v)).mpr hneg)

theorem gap {o p x y : Site} {r s : ℕ} (hrs : r ≤ s)
    (hd : Disjoint (move o (box (4*r))) (move p (box (4*s))))
    (hx : x ∈ move o (box (2*r))) (hy : y ∈ move p (box s)) :
    4*(r:ℝ) ≤ ‖x-y‖ := by
  have hcent := center_gap hd
  have hx' := StatisticalMechanics.Stiffness.Walk.mem_ball.mp hx
  have hy' := StatisticalMechanics.Stiffness.Walk.mem_ball.mp hy
  have hdist : dist o p ≤ dist o x + dist x y + dist y p := by
    have h₁ := dist_triangle o x p
    have h₂ := dist_triangle x y p
    linarith only [h₁,h₂]
  rw [dist_comm o x] at hdist
  rw [← dist_eq_norm]
  have hrs' : (r:ℝ) ≤ s := by exact_mod_cast hrs
  push_cast at hcent hx'
  linarith only [hcent,hx',hy',hdist,hrs']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box
end
