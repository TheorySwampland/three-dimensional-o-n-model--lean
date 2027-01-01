module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Aperture
import Mathlib.Tactic.Linarith

/-! The reference circle may coincide with a polar support
at a half turn. Before the half turn both pole and middle centre are
at least the required distance from its centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Real Metric Set
open Bow.Fan (Chart Data size offset line front back convexChart concaveChart)
open Latitude (widths)
open scoped Classical

def reference (g : Chart) (r : ℝ) : Mark := (g.center r,g.radius r)

variable {θ d r u β w l b γ : ℝ}

theorem line_good (h : Data θ d r) (b v t : ℝ) :
    Good (reference (line b (front θ d b v) (back θ d b t)) r) := by
  have hg := Fan.wide h.base h.turn b (b+v) (b+t)
  have hc := hg.small _ h.radius
  have hh := hg.size _ h.radius
  exact ⟨hc.trans (by norm_num),(by norm_num : (1:ℝ)/20 ≤ 2/25).trans hh.1,
    hh.2.trans (by norm_num)⟩

theorem line_pole {ρ s : ℝ} (h : w^3 ≤ γ) : Split w (γ • Fan.unit b,ρ) (0,s) := by
  apply Split.by_center
  dsimp only
  rw [dist_zero_right,norm_smul,Fan.unit_norm,mul_one,Real.norm_eq_abs]
  exact h.trans (le_abs_self _)

namespace Panel

theorem distinct (p : Panel θ d u β w l) (hr : r ∈ widths) (b v t : ℝ) (hu : u ≤ π/2)
    (he : (front θ d b v r-back θ d b t r)/2 ∈ Icc (w^3) (offset θ d r-w^3)) :
    Basis w 6 (insert (reference (line b (front θ d b v) (back θ d b t)) r)
      (shell θ d r b u)) := by
  refine (p.shell_set hr b).add (line_good (p.scene.view hr) b v t) ?_
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact line_pole he.1
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact line_pole he.1
  exact p.line_base hr b _ _ he.2 hu i hi

theorem outer_basis (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) :
    Basis w 6 (insert (reference (convexChart θ d b u) r) (shell θ d r b u)) := by
  have h := p.scene.view hr
  rcases p.sector with hu|rfl
  · refine p.distinct hr b 0 u hu ⟨?_,?_⟩
    · linarith only [(root_sum h b).1,(p.floor hr b hu).2,p.separate hr,pow_pos p.pos 3]
    linarith only [(root_sum h b).1,p.back_space hr b]
  have he : reference (convexChart θ d b π) r = large θ d r := by
    dsimp only [reference,convexChart,line,large]
    rw [(root_sum h b).1,(root_pi h b).2,sub_self,zero_div,zero_smul,add_self_div_two]
  have hm : large θ d r ∈ shell θ d r b π := Finset.mem_insert_self ..
  rw [he,Finset.insert_eq_of_mem hm]
  have hh := p.shell_set hr b
  exact ⟨hh.count.trans (by decide),hh.marks,hh.separate⟩

theorem inner_basis (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) :
    Basis w 6 (insert (reference (concaveChart θ d b u) r) (shell θ d r b u)) := by
  have h := p.scene.view hr
  rcases p.sector with hu|rfl
  · refine p.distinct hr b u 0 hu ⟨?_,?_⟩
    · linarith only [(root_sum h b).2,(p.floor hr b hu).1,p.separate hr,pow_pos p.pos 3]
    linarith only [(root_sum h b).2,p.front_space hr b]
  have he : reference (concaveChart θ d b π) r = small θ d r := by
    dsimp only [reference,concaveChart,line,small]
    rw [(root_sum h b).2,(root_pi h b).1,sub_self,zero_div,zero_smul,add_self_div_two]
  have hm : small θ d r ∈ shell θ d r b π := by simp [shell]
  rw [he,Finset.insert_eq_of_mem hm]
  have hh := p.shell_set hr b
  exact ⟨hh.count.trans (by decide),hh.marks,hh.separate⟩

theorem pair_basis (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) (hu : u ≤ π/2) :
    Basis w 4 (insert (reference (line b (front θ d b u) (back θ d b u)) r) (base θ d r b u)) := by
  have h := p.scene.view hr
  refine (p.base_set hr b).add (line_good h b u u) ?_
  refine p.line_base hr b _ _ ?_ hu
  rw [center h b u]
  linarith only [p.shift hr,pow_pos p.pos 3]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
