module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Prepare
import Mathlib.Tactic.Linarith

/-! The smaller gap is used for sampling only. Occupation estimates
still compare the two outside bands of the entire shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem

open MeasureTheory Finset StatisticalMechanics
open Budget.Plan

variable {ν : Channel.State} {n B q p : ℕ} {M δ m N : ℝ}
    (g : Problem n M δ m B) (hδ : 0 < δ) (i : Fin n)

def coreGap : Gap g.y g.R ∅ where
  a := g.low i
  b := g.high i
  one := (g.left_le hδ i).trans (g.zones hδ i).1
  lt := by unfold low high; linarith [g.layout.width i]
  two := (g.zones hδ i).2.2.1.trans ((g.zones hδ i).2.2.2.trans (by norm_num))
  P := g.P
  Q := ∅
  inside := g.P_inside.trans (ball_mono ((g.left_le hδ i).trans (g.zones hδ i).1))
  outside := by simp
  left_free := by simp
  right_free := by simp

theorem core_width : δ / 3 ≤ (g.coreGap hδ i).width := by
  change δ / 3 ≤ (g.a i + 2*g.b i) / 3 - (2*g.a i + g.b i) / 3
  linarith [g.layout.width i]

theorem core_sides : (g.corridor hδ i).low ≤ (g.coreGap hδ i).low ∧
    (g.coreGap hδ i).high ≤ (g.corridor hδ i).high :=
  ⟨(g.side hδ i).1.trans (g.coreGap hδ i).first.le,
    (g.coreGap hδ i).third.le.trans (g.side hδ i).2⟩

variable (t : Grid ν g.R N)

theorem center_grid : t.W (g.coreGap hδ i) g.J ⊆ g.center i :=
  Budget.Geometry.region_middle.trans (sdiff_subset_sdiff
    (ball_mono (g.coreGap hδ i).third.le) (ball_mono (g.coreGap hδ i).first.le))

theorem distance_grid : ∀ x ∈ t.W (g.coreGap hδ i) g.J, ∀ y ∈ g.J ∪ g.P,
    3 * (N^(-(4*t.β)) * g.R) ≤ dist x y :=
  fun x hx y hy => (t.distance (g.coreGap hδ i) x hx y hy).trans_eq (dist_eq_norm x y).symm

theorem avoids_grid (hm : 1 ≤ m) (hn : m ≤ N) (hl : ((343:ℕ):ℝ)+343 ≤ N)
    (hb : N ≤ m^q)
    (ha : Bridge.Mean ν (t.law (t.U (g.coreGap hδ i) g.J))
      (g.corridor hδ i).left.band (g.corridor hδ i).right.band
      (fun ω => g.J ∪ t.A (t.U (g.coreGap hδ i) g.J) ω) g.Λ g.R
      (2 / N ^ (Bridge.exponent p (q*4+2)))) :
    g.Avoids hδ i ν (t.law (t.U (g.coreGap hδ i) g.J))
      (t.A (t.U (g.coreGap hδ i) g.J)) (q*4) p 2 := by
  refine ⟨fun _ => measurable_of_countable _,?_,⟨ha.finite,ha.bound.trans ?_⟩⟩
  · intro ω
    obtain ⟨T,ht,he⟩ := g.rect
    obtain ⟨S,hs,hu⟩ := t.count (g.coreGap hδ i) T ht hl he ω
    exact ⟨S,hs,hu.trans (by rw [pow_mul]; exact pow_le_pow_left₀ (zero_le_one.trans t.size.one) hb 4)⟩
  · have h : 0 < m := zero_lt_one.trans_le hm
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num)
      (pow_pos h _) (pow_le_pow_left₀ h.le hn _)) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Problem
end
