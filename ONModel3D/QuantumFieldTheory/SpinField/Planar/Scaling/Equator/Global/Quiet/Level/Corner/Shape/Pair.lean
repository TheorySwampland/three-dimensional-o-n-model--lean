module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Matching a separated pair of changes to the two arc bands of the
circular estimate. The radius and the amount of extra room for the
second interface are both allowed to vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape

open Filter Metric Real Set
open scoped Topology

variable {a b α β c d r s t h B C K L ε : ℝ} {z : ℂ}

open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {f g u : C(Circle, ℝ)}

open Chart (fringe fringe_open)
open Corner.Partition (ChangesPair)

variable {S T : Set Circle}

variable {p : Circle} {i j : ℝ}

/-- The two increases are on disjoint arcs. The base agrees with the
reference disk in between them. -/
structure Edges (u f g : C(Circle, ℝ)) (p : Circle) (i j : ℝ) : Prop where
  left : 0 ≤ i
  less : i < j
  right : j ≤ 2
  first : 0 ≤ f
  second : 0 ≤ g
  inner : ∀ x, i < dist x p → f x = 0
  outer : ∀ x, dist x p < j → g x = 0
  gap : ∀ x, i < dist x p → dist x p < j → u x = 0

private theorem Edges.meet (e : Edges u f g p i j) (a b r h : ℝ) :
    region a b r (h • (u+f)) ∩ region a b r (h • (u+g)) ⊆ region a b r (h • u) := by
  rintro z ⟨hz,hy⟩
  by_cases ht : i < dist (direction z) p
  · simpa only [region,mem_ofPred_eq,ContinuousMap.smul_apply,ContinuousMap.add_apply,
      e.inner _ ht,add_zero] using hz
  · simpa only [region,mem_ofPred_eq,ContinuousMap.smul_apply,ContinuousMap.add_apply,
      e.outer _ ((not_lt.mp ht).trans_lt e.less),add_zero] using hy

theorem enlarge (a b r : ℝ) (hh : 0 < h) (hf : 0 ≤ f) :
    region a b r (h • u) ⊆ region a b r (h • (u+f)) := by
  refine region_mono fun z => add_le_add le_rfl ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hf z)) hh.le

theorem Edges.changes (e : Edges u f g p i j) (w : Room a b α β) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r ∈ Ioo α β, ∀ d ∈ Ioo 0 h,
      ChangesPair (ball 0 (radius r)) (fringe (radius r) (c*h) (closedBall p i))
        (fringe (radius r) (c*h) (ball p j)ᶜ)
        (region a b r (h • u)) (region a b r (h • (u+f))) (region a b r (h • (u+g)))
        (region a b (r+d) (h • u)) := by
  obtain ⟨C,hC,hc⟩ := w.radius_lipschitz
  let B := ‖u‖ + ‖u+f‖ + ‖u+g‖
  have h₀ : ‖(0:C(Circle, ℝ))‖ ≤ B := by rw [norm_zero]; unfold B; positivity
  have h₁ : ‖u‖ ≤ B := by unfold B; linarith only [norm_nonneg (u+f),norm_nonneg (u+g)]
  have h₂ : ‖u+f‖ ≤ B := by unfold B; linarith only [norm_nonneg u,norm_nonneg (u+g)]
  have h₃ : ‖u+g‖ ≤ B := le_add_of_nonneg_left (by positivity)
  refine ⟨C*B+1,by unfold B; positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,w.fit_base u,w.fit_base (u+f),w.fit_base (u+g),
    w.fit u] with h hh hu hf hg ht
  intro r hr d hd
  have hp : 0 < h := hh
  have hq := w.inside hr
  have hz : Fits a b r (h • (0:C(Circle, ℝ))) := fun x => by simpa using hq
  let S := closedBall p i
  let T := (ball p j)ᶜ
  have he (x : Circle) (hx : x ∉ S ∪ T) : u x = 0 ∧ f x = 0 := by
    have ha : i < dist x p := lt_of_not_ge fun h => hx (Or.inl (mem_closedBall.mpr h))
    have hb : dist x p < j := lt_of_not_ge fun h => hx (Or.inr (mt mem_ball.mp (not_lt.mpr h)))
    exact ⟨e.gap x ha hb,e.inner x ha⟩
  refine ⟨w.open_region _ _,w.open_region _ _,w.open_region _ _,w.bounded_region _ _,
    w.open_region _ _,fringe_open _ _ _,closure_region w.toZone (hu _ hr)
      (ht _ hr d (Ioo_subset_Icc_self hd)) (lt_add_of_pos_right _ hd.1),
    enlarge _ _ _ hp e.first,e.meet _ _ _ _,?_,?_,?_,?_⟩
  · have hl := band (S := S ∪ T) hq hp hz (hu _ hr) h₀ h₁ hC hc (by
      intro x hx
      by_contra hn
      simp [(he x hn).1] at hx)
    rw [smul_zero,region_zero w.toZone hq] at hl
    exact subset_closure.trans (hl.trans (fringe_union _ _ _ _))
  · have hl := band (S := S ∪ T) hq hp (hf _ hr) hz h₂ h₀ hC hc (by
      intro x hx
      by_contra hn
      simp [(he x hn).1,(he x hn).2] at hx)
    rw [smul_zero,region_zero w.toZone hq] at hl
    exact subset_closure.trans (hl.trans (fringe_union _ _ _ _))
  · refine subset_closure.trans (band hq hp (hf _ hr) (hu _ hr) h₂ h₁ hC hc ?_)
    intro x hx
    exact mem_closedBall.mpr (le_of_not_gt fun h => by simp [e.inner _ h] at hx)
  · refine band hq hp (hg _ hr) (hu _ hr) h₃ h₁ hC hc ?_
    intro x hx h
    simp [e.outer x (mem_ball.mp h)] at hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner.Shape
