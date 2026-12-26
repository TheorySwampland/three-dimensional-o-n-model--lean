module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Case
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample.Sum

/-! Conditioning on the box of each first endpoint leaves all the internal cell offsets and shifts available for cancellation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample

open Finset

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}

open MeasureTheory
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

def grid (A : Layout B f) (R W : ℕ) (a : Tag f n) :=
  Box.grid (Box.height A R W a) (Box.span R W)

def grids (A : Layout B f) (R W : ℕ) (D : Finset (Tag f n)) :=
  sample (grid A R W) D

def pinned (A : Layout B f) (K W : ℕ) (r : Fin n → Fin B) (ξ : Tag f n → Site) (a : Tag f n) :=
  (A.domain K r a).filter fun y => Box.index A.p W y.1 = ξ a

def slice (A : Layout B f) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R K W : ℕ) (r : Fin n → Fin B) (D : Finset (Tag f n)) (ξ : Tag f n → Site) :=
  ∑ z ∈ sample (pinned A K W r ξ) D,
    (∏ a ∈ D, A.coeff r a (z a)) * connected i j ν R A.p (A.w ∘ r) z D

def location (A : Layout B f) (W : ℕ) (D : Finset (Tag f n)) (z : Tag f n → Mark) :=
  paste D (anchor A.p W z) 0

theorem location_mem (h : A.Good g W R k K ε b) (hW : 1 ≤ W)
    (hz : z ∈ sample (A.domain K r) D) : location A W D z ∈ grids A R W D := by
  refine mem_sample.2 ⟨fun a ha => ?_,fun _ ha => ite_eq_right ha⟩
  rw [location,paste,ite_eq_left ha]
  have hey := (mem_sample.1 hz).1 _ ha
  cases a with
  | inl e =>
    exact Box.fine_grid h hW (mem_product.1 (show z (.inl e) ∈ fineSet (A.V e) from hey)).1
  | inr e =>
    have he : z (.inr e) ∈ coarseSet K (A.S (r e)) := hey
    have hh : Box.height A R W (Sum.inr e : Tag f n) = 2 := by simp [Box.height,Layout.except]
    rw [grid,hh]
    exact Box.grid_mem hW (h.layers.range _ (mem_product.1 he).1)
      (Nat.mul_le_mul_left _ (h.layers.depth _).2)

theorem pinned_mem :
    z ∈ sample (pinned A K W r ξ) D ↔
      z ∈ sample (A.domain K r) D ∧ ∀ a ∈ D, anchor A.p W z a = ξ a := by
  simp only [mem_sample,pinned,mem_filter,anchor,forall_and]
  tauto

theorem pinned_eq (hξ : ξ ∈ grids A R W D) :
    (sample (A.domain K r) D).filter (fun z => location A W D z = ξ) =
      sample (pinned A K W r ξ) D := by
  ext z
  rw [mem_filter,pinned_mem]
  refine and_congr_right fun _ => ⟨fun h a ha => ?_,fun h => ?_⟩
  · exact (show location A W D z a = anchor A.p W z a from ite_eq_left ha).symm.trans (congrFun h a)
  · funext a
    by_cases ha : a ∈ D
    · exact (ite_eq_left ha).trans (h a ha)
    · exact (ite_eq_right ha).trans ((mem_sample.1 hξ).2 _ ha).symm

theorem block_sum (h : A.Good g W R k K ε b) (hW : 1 ≤ W) (r : Fin n → Fin B)
    (D : Finset (Tag f n)) :
    A.block i j ν R K r D = ∑ ξ ∈ grids A R W D, slice A i j ν R K W r D ξ := by
  unfold Layout.block contribution weighted
  rw [← sum_fiberwise_of_maps_to (fun _ hz => location_mem h hW hz)]
  exact sum_congr rfl fun ξ hξ => by rw [pinned_eq hξ]; rfl

theorem isolated_congr (τ X : ℝ) {x y : Tag f n → Site} (h : ∀ i ∈ D, x i = y i) :
    isolated τ X D x = isolated τ X D y := by
  refine filter_congr fun i hi => ?_
  rw [h i hi]
  exact exists_congr fun _ => and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun hj => by rw [h j hj]

theorem filter_sum (h : A.Good g W R k K ε b) (hW : 1 ≤ W) (r : Fin n → Fin B)
    (D : Finset (Tag f n)) (τ : ℝ) (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ z ∈ sample (A.domain K r) D with Q #(isolated τ (R/W:ℝ) D (anchor A.p W z)),
      (∏ a ∈ D, A.coeff r a (z a)) * connected i j ν R A.p (A.w ∘ r) z D) =
      ∑ ξ ∈ grids A R W D with Q #(isolated τ (R/W:ℝ) D ξ), slice A i j ν R K W r D ξ := by
  rw [sum_filter, ← sum_fiberwise_of_maps_to (fun _ hz => location_mem h hW hz),sum_filter]
  refine sum_congr rfl fun ξ hξ => ?_
  rw [pinned_eq hξ,slice, ite_sum_zero]
  refine sum_congr rfl fun z hz => ?_
  simp only [isolated_congr τ (R/W:ℝ) (pinned_mem.1 hz).2]

theorem sparse_sum (h : A.Good g W R k K ε b) (hW : 1 ≤ W) (r : Fin n → Fin B)
    (D : Finset (Tag f n)) (τ : ℝ) (q : ℕ) :
    A.sparse i j ν R K W r D τ q =
      ∑ ξ ∈ grids A R W D with #D ≤ q * #(isolated τ (R/W:ℝ) D ξ), slice A i j ν R K W r D ξ :=
  filter_sum h hW r D τ fun t => #D ≤ q*t

theorem crowded_sum (h : A.Good g W R k K ε b) (hW : 1 ≤ W) (r : Fin n → Fin B)
    (D : Finset (Tag f n)) (τ : ℝ) (q : ℕ) :
    A.crowded i j ν R K W r D τ q =
      ∑ ξ ∈ grids A R W D with q * #(isolated τ (R/W:ℝ) D ξ) < #D, slice A i j ν R K W r D ξ :=
  filter_sum h hW r D τ fun t => q*t < #D

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Resample
end
