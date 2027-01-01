module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket.Debit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Account
import Mathlib.Tactic.Linarith

/-! Contain paid sections in a half protection ball. An active
label also remembers the distance of its source from the root of
the current branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open MeasureTheory Metric Set
open Atlas (area)
open Atlas.Gap (cover cover_measurable)
open QFTInfra.Foundation (radius)
variable {g : Graph} {z w : Atlas.Space} {K C B D R s r : ℝ}
    {U V : Set Atlas.Space}

variable {A T : Section}

variable {d : ℝ} {i j k : Fin g.word.1} {x : Item} {a : Atlas.Space}


def Inside (g : Graph) (d B : ℝ) (i : Fin g.word.1) (r : ℝ) (a : Atlas.Space) :=
  r ≤ g.finalScale B i ∧ a ∈ region g (d/2) B i

def Live (g : Graph) (z : Atlas.Space) (K B : ℝ) (i : Fin g.word.1)
    (A : Section) (x : Item) :=
  ∃ j, dist (g.point j) (g.point i) ≤ g.finalScale B i ∧
    g.initialScale j ≤ K*x.first ∧
    dist (Atlas.chart z x.center) (g.point j) + x.first ≤ K*x.first ∧
    ∀ r, K*x.first ≤ r → Disjoint (ball (g.point j) r) (A r)

theorem Live.active (h : Live g z K B i A x) : Active g z K A x := by
  obtain ⟨k,_,hk⟩ := h
  exact ⟨k,hk⟩

theorem apart (hd : 4 ≤ d) (hb : 1 ≤ B) (h : g.Separate d B i j)
    (ha : Inside g d B i r a) (hk : dist (g.point k) (g.point j) ≤ g.finalScale B j) :
    a ∉ ball (g.point k) r := by
  intro he
  have hu := dist_triangle (g.point i) a (g.point j)
  rw [dist_comm (g.point i) a] at hu
  unfold Graph.Separate at h
  linarith only [h,ha.1,mem_ball.mp ha.2,hk,mem_ball.mp he,hu,dist_triangle a (g.point k) (g.point j),
    mul_le_mul_of_nonneg_right hd (Graph.final_pos (g := g) hb i).le,
    mul_le_mul_of_nonneg_right hd (Graph.final_pos (g := g) hb j).le,Graph.final_pos (g := g) hb i,Graph.final_pos (g := g) hb j]

theorem apart_paid (hd : 4 ≤ d) (hb : 1 ≤ B) (h : g.Separate d B i j)
    (ha : Inside g d B i r a) (ha' : Inside g d B j r a) : False := by
  have hu := dist_triangle (g.point i) a (g.point j)
  rw [dist_comm (g.point i) a] at hu
  unfold Graph.Separate at h
  linarith only [h,mem_ball.mp ha.2,mem_ball.mp ha'.2,hu,
    mul_le_mul_of_nonneg_right hd (Graph.final_pos (g := g) hb i).le,
    mul_le_mul_of_nonneg_right hd (Graph.final_pos (g := g) hb j).le,
    Graph.final_pos (g := g) hb i,Graph.final_pos (g := g) hb j]

theorem apart_swap (h : g.Separate d B i j) : g.Separate d B j i := by
  rw [Graph.Separate,add_comm,dist_comm]
  exact h

theorem Live.join (hd : 4 ≤ d) (hb : 1 ≤ B)
    (ht : ∀ r a, a ∈ T r → ∃ j, g.Separate d B j i ∧ Inside g d B j r a)
    (h : Live g z K B i A x) : Live g z K B i (A ⊔ T) x := by
  obtain ⟨k,hk,hu,hv,ho⟩ := h
  refine ⟨k,hk,hu,hv,fun r hr => Set.disjoint_left.mpr ?_⟩
  intro y hy hy'
  rcases hy' with h₁|h₁
  · exact Set.disjoint_left.mp (ho r hr) hy h₁
  obtain ⟨j,hj,hj'⟩ := ht _ _ h₁
  exact apart hd hb hj hj' hk hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end

/-! Inside a parent, every paid child section ends below half the
first radius. A new cut can therefore absorb all child sections. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal
open MeasureTheory Metric Set
open Atlas (area)
open Atlas.Gap (cover cover_measurable)
open QFTInfra.Foundation (radius)
variable {g : Graph} {z w : Atlas.Space} {K C B D R s r : ℝ}
    {U V : Set Atlas.Space}

variable {A T : Section}

variable {d : ℝ} {i j k : Fin g.word.1} {x : Item} {a : Atlas.Space}


theorem extent (hd : 4 ≤ d) (h : g.Enclosed d B i j) :
    dist (g.point i) (g.point j) + d * g.finalScale B i < g.initialScale j := by
  exact h.trans_le (mul_le_mul_of_nonneg_left
    ((g.word.2 j).hole_le (by linarith only [hd])) (Atlas.unit_pos _).le)

theorem Inside.parent (hd : 4 ≤ d) (hb : 1 ≤ B) (h : g.Enclosed d B i j)
    (ha : Inside g d B i r a) :
    r ≤ g.initialScale j / 2 ∧ a ∈ region g (d/2) B j := by
  have hu := extent hd h
  have hf := Graph.final_pos (g := g) hb i
  have hg := Graph.final_pos (g := g) hb j
  have ht := mul_le_mul_of_nonneg_right hd hf.le
  constructor
  · linarith only [hu,ha.1,dist_nonneg (x := g.point i) (y := g.point j),ht,hf]
  refine mem_ball.mpr ((dist_triangle a (g.point i) (g.point j)).trans_lt ?_)
  linarith only [hu,mem_ball.mp ha.2,Graph.initial_le (g := g) hb j,ht,hf,
    mul_le_mul_of_nonneg_right hd hg.le,hg]

theorem Inside.outer (hd : 4 ≤ d) (hb : 1 ≤ B) (h : g.Enclosed d B i j)
    (ha : Inside g d B i r a) : Inside g d B j r a := by
  obtain ⟨hr,ha'⟩ := ha.parent hd hb h
  exact ⟨hr.trans ((half_le_self (g.initial_pos j).le).trans (Graph.initial_le hb j)),ha'⟩

theorem Live.parent (hd : 4 ≤ d) (hb : 1 ≤ B) (h : g.Enclosed d B i j)
    (hx : Live g z K B i A x) : Live g z K B j A x := by
  obtain ⟨k,hk,hk'⟩ := hx
  refine ⟨k,(dist_triangle _ (g.point i) _).trans ?_,hk'⟩
  have hf := Graph.final_pos (g := g) hb i
  linarith only [extent hd h,hk,Graph.initial_le (g := g) hb j,
    mul_le_mul_of_nonneg_right hd hf.le,hf]

def reserveAt (g : Graph) (d B : ℝ) (i : Fin g.word.1) (R : ℝ) :=
  clip g (region g (d/2) B i) (R/2)

theorem valid_seal (g : Graph) (d B : ℝ) (i : Fin g.word.1) (R : ℝ) :
    Valid (reserveAt g d B i R) :=
  valid_clip _ measurableSet_ball _

theorem sealed (hR : R ≤ g.finalScale B i) (hb : 1 ≤ B)
    (ha : a ∈ reserveAt g d B i R r) :
    a ∈ cover g.point g.initialScale r ∧ Inside g d B i r a := by
  by_cases hr : r ≤ R/2
  · rw [reserveAt,clip,ite_eq_left hr] at ha
    exact ⟨ha.2,by linarith only [hr,hR,Graph.final_pos (g := g) hb i],ha.1⟩
  rw [reserveAt,clip,ite_eq_right hr] at ha
  contradiction

theorem Live.reserveAt {a₀ : Point 2} (hb : 1 ≤ B) (hj : g.point i = Atlas.chart z a₀) (hr : 0 < R)
    (h₁ : g.initialScale i ≤ R) (h₂ : R ≤ K*x.first)
    (h₃ : radius (x.center-a₀)+x.first ≤ K*x.first) :
    Live g z K B i (Pocket.reserveAt g d B i R) x := by
  refine ⟨i,(dist_self _).trans_le (Graph.final_pos (g := g) hb i).le,
    h₁.trans h₂,?_,?_⟩
  · rw [hj]
    exact (add_le_add (Atlas.chart_short ..) le_rfl).trans h₃
  intro r hh
  rw [Pocket.reserveAt,clip,ite_eq_right (by linarith only [hh,h₂,hr] : ¬r ≤ R/2)]
  exact Set.disjoint_empty _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Pocket
end
