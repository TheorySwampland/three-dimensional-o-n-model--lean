module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Chart.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Apply
import Mathlib.Tactic.Linarith

/-! A selected path pays for every occupied cell up to the full size of its own observation window. The bound is one width per hit. -/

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

variable {σ : Sensor L}
    {g : Scene L ℓ N v R o σ} {G : Scene L ℓ M w R z σ}
    {r : Issue L n → Prop} {d k : ℕ}
    {s : Query L n ℓ N v R o} {S : Query L n ℓ M w R z}

open March (Band Zone Visit)
open Mesh (capacity)
open Ledger (Stamp)
open Shield.Tree (expense)
open Raw.Gate (list warning registered)
open Frontier (Batch)
variable {α δ β : ℝ} {m₀ : ℕ}

theorem list_price {T U : Type} [DecidableEq U] [Fintype T]
    {G : Shield.Tree.Balls T Space} {Z : Zone G} {D : Frontier.Layout T}
    {a b₀ ρ θ q l t : ℝ} {j₀ : ℕ} {I : Finset T}
    (H : Stamp Space U) (h₁ : (256:ℝ)^(2*m₀+1) ≤ H.ratio)
    (h₂ : 1024 ≤ H.ratio) (hh : H.horizon ≤ 2*v)
    (c : Raw.Budget G grid m₀ a b₀ ρ α θ q)
    (b : Band Z D m₀ j₀ (wideLength v t) v t l)
    (hI : I ∈ (list c b (Nat.cast_nonneg _)).lists) :
    (H.book G I).card ≤ H.due b₀ * I.card := by
  obtain ⟨w,hw,⟨hs,hk⟩,_⟩ := Sweep.mem_choices.mp hI
  have hm := (registered c b (Nat.cast_nonneg _) hI).2.1
  have hu : 0 ≤ H.ratio := (by norm_num : (0:ℝ) ≤ 1024).trans h₂
  refine path_price H c.count h₁ b.radius hw hs hk ?_
  exact (wide_horizon (Nat.cast_nonneg v) b.radius h₂ hh).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) b.radius.le) hu)

namespace Scene

def entry (g : Scene L ℓ N v R o σ) (r : Issue L n → Prop)
    (m₀ : ℕ) (h : ℝ) (s : Query L n ℓ N v R o) :=
  (directory L ℓ N g.positive).stem (1/span R (ranks n R) m₀) h
    ((g.mesh r).center s) ((g.mesh r).radius s)

def bookAt (g : Scene L ℓ N v R o σ) (r : Issue L n → Prop)
    (m₀ : ℕ) (h : ℝ) (I : Finset (Query L n ℓ N v R o)) :=
  I.biUnion (g.entry r m₀ h)

variable {C : Choice R (ranks n R) m₀ α δ β} {I : Finset (Query L n ℓ N v R o)}
    {Z : Zone (g.mesh r).balls} {D : Frontier.Layout (Query L n ℓ N v R o)}
    {l : ℝ} {j₀ : ℕ}

set_option maxHeartbeats 1200000 in
theorem book_bound (c : Choice R (ranks n R) m₀ α δ β)
    (b : Band Z D m₀ j₀ (wideLength v (span R (ranks n R) m₀))
      v (span R (ranks n R) m₀) l)
    (hI : I ∈ (list (c.budget (g.mesh r)) b (Nat.cast_nonneg _)).lists) :
    (g.bookAt r m₀ v I).card ≤ dueAt n R m₀ * I.card := by
  have hs := zero_lt_one.trans_le c.big
  let A := directory L ℓ N g.positive
  let H : Stamp Space L.Index := A.stamp (one_div_pos.mpr hs)
    (div_le_self zero_le_one c.big) (ratio_large (ranks n R) (R^2) m₀) v
  have ht : (v:ℝ) ≤ 2*v := by linarith only [Nat.cast_nonneg (α := ℝ) v]
  have hr : (256:ℝ)^(2*m₀+1) ≤ ratio (ranks n R) (R^2) m₀ := le_max_left _ _
  have he := list_price (m₀ := m₀) (G := (g.mesh r).balls) (Z := Z)
    (v := v) (t := span R (ranks n R) m₀) (I := I) (D := D) (j₀ := j₀)
    (a := capacity R (ranks n R) 1) (b₀ := capacity R (ranks n R) (2*m₀))
    (ρ := price R) (α := α) (θ := theta R) (q := gain R δ) (l := l)
    H hr c.long ht (c.budget (g.mesh r)) b hI
  exact he

set_option maxHeartbeats 750000 in
theorem book_count (g : Scene L ℓ N v R o σ)
    (c : Choice R (ranks n R) m₀ α δ β) (r : Issue L n → Prop)
    (k d : ℕ) (I : Finset (Query L n ℓ N v R o)) :
    (course (folder c g.positive g.raised r) (N-k) (N+1-d)).nodes 1 I =
      (g.bookAt r m₀ (2*R) I).card := by
  change (g.bookAt r m₀ (capAt m ℓ N R 1) I).card = _
  rw [capAt,Nat.add_sub_cancel,min_self,size_self,mul_one]

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
