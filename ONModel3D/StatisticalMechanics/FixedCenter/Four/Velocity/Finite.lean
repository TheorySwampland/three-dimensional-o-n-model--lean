module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Slope

/-! On bounded records, the single-edge Lipschitz estimate cancels both small-radius denominators. Only these integrability estimates may depend on the full finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (turn snapshot rate U W)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (t : E → ℝ) {s K L : ℝ} {x : Snapshot N V E}

theorem response_bound (hs : 0 < s) (K : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x : Snapshot N V E, Flow.Bounded K x.1 →
      (∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) → ∀ i,
      U G t s x i ≤ L * (G.amp x.1 true i * G.T x.1 s x.2 true i) ∧
      W G t s x i ≤ L * (G.T x.1 s x.2 true i / s) := by
  obtain ⟨L,hL,h⟩ := slope_bound (Leaf.src G.u G.v) (Leaf.dst V)
    (Leaf.bias t) (max (|K| * 2) (2/s))
  refine ⟨L,hL,fun x hq hT i => ?_⟩
  have hb (e : Leaf.Bond E) : Rotation.strength G s x e ≤ max (|K| * 2) (2/s) := by
    rcases e with ⟨j,p⟩
    cases p
    · exact (div_le_div_of_nonneg_right (hT j).2 hs.le).trans (le_max_right _ _)
    exact (mul_le_mul ((hq.amp G true j).trans (le_abs_self _)) (hT j).2
      (norm_nonneg _) (abs_nonneg _)).trans (le_max_left _ _)
  have hh (e) := (le_abs_self _).trans (h _ (Swing.strength_nonneg G hs x) hb e)
  rw [U, W, Leaf.terminal_eq, Leaf.central_eq]
  exact ⟨hh (Leaf.k i),hh (Leaf.c i)⟩

theorem primary_cancel (p : Bool) (i : Side E) (hL : 0 ≤ L)
    (hu : U G t s x i ≤ L * (G.amp x.1 true i * G.T x.1 s x.2 true i)) :
    coeff G t s p false x i ≤ L * G.T x.1 s x.2 true i *
      (radius G p false x i * radius G (!p) true x i) := by
  have hT : 0 ≤ G.T x.1 s x.2 true i := norm_nonneg _
  have hn := radius_nonneg G p false x i
  have hm := radius_nonneg G (!p) true x i
  simp only [coeff, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : radius G p true x i = 0
  · rw [hz, div_zero, mul_zero]
    positivity
  refine (mul_le_mul_of_nonneg_right hu
    (div_nonneg hn (radius_nonneg G p true x i))).trans_eq ?_
  rw [← radius_mul G p]
  field_simp

theorem shifted_cancel (p : Bool) (i : Side E) (hs : 0 < s) (ht : 0 < G.T x.1 s x.2 true i)
    (hu : U G t s x i ≤ L * (G.amp x.1 true i * G.T x.1 s x.2 true i))
    (hw : W G t s x i ≤ L * (G.T x.1 s x.2 true i / s)) :
    coeff G t s p true x i ≤ (s*L*G.amp x.1 true i + L) *
      (radius G p false x i * radius G (!p) true x i) := by
  simp only [coeff, ↓reduceIte]
  apply mul_le_mul_of_nonneg_right _
    (mul_nonneg (radius_nonneg G _ _ _ _) (radius_nonneg G _ _ _ _))
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add hu hw) ht.le) hs.le).trans_eq ?_
  field_simp

theorem uniform_coeff (hs : 0 < s) (K : ℝ) :
    ∃ M : ℝ, ∀ x : Snapshot N V E, Flow.Bounded K x.1 →
      (∀ i, G.T x.1 s x.2 true i ∈ Set.Icc (1/2:ℝ) 2) → ∀ p k i,
      |coeff G t s p k x i| ≤ M := by
  obtain ⟨L,hL,h⟩ := response_bound G t hs K
  refine ⟨max (L*2) (s*L*|K| + L) * |K|,fun x hq hT p k i => ?_⟩
  obtain ⟨hu,hw⟩ := h x hq hT i
  have h₁ := mul_nonneg (radius_nonneg G p false x i) (radius_nonneg G (!p) true x i)
  have h₂ := (radius_mul_le G hq p i).trans (le_abs_self _)
  rw [abs_of_nonneg (coeff_nonneg G t hs _ _ _ _)]
  cases k
  · refine (primary_cancel G t p i hL hu).trans (mul_le_mul ?_ h₂ h₁ (by positivity))
    exact (mul_le_mul_of_nonneg_left (hT i).2 hL).trans (le_max_left _ _)
  refine (shifted_cancel G t p i hs (Difference.pos_of_box G hT i) hu hw).trans
    (mul_le_mul ?_ h₂ h₁ (by positivity))
  exact (add_le_add_left (mul_le_mul_of_nonneg_left
    ((hq.amp G true i).trans (le_abs_self _)) (by positivity : 0 ≤ s*L)) L).trans
    (le_max_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
