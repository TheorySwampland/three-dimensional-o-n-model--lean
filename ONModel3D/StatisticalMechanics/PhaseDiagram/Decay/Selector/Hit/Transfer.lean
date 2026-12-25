module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Limit
import Mathlib.Tactic

/-! Predictions of the first two orders in the boundary state. The hit estimate
reduces to a bound on their direction pairing, plateau/hit.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site} {δ c : ℝ} {i j : Fin N}

open Stiffness.Predict (given coord)
open Far.Domination (pole inner_axis)

abbrev Index (N : ℕ+) := Fin N ⊕ (Fin N × Fin N)

/-- Coordinates of the vector and the table at a spin. -/
def entry : Index N → Spin N → ℝ
  | .inl a, s => s.val a
  | .inr (a,b), s => s.val a * s.val b

theorem continuous_entry (a : Index N) : Continuous (entry a) := by
  have hc (i : Fin N) : Continuous fun s : Spin N => s.val i :=
    (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal
  cases a with
  | inl i => exact hc i
  | inr p => exact (hc p.1).mul (hc p.2)

theorem abs_entry (a : Index N) (s : Spin N) : |entry a s| ≤ 1 := by
  have h (i : Fin N) : |s.val i| ≤ 1 := by
    rw [← inner_axis i]
    exact (abs_real_inner_le_norm _ _).trans_eq (by simp [pole, norm_eq_of_mem_sphere])
  cases a with
  | inl i => exact h i
  | inr p =>
    rw [entry, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h _)).trans (h _)

/-- Magnetic and quadratic predictions from `B`. -/
structure Response (ν : ProbabilityMeasure (SpinConfiguration N)) (B : Finset Site) (y : Site)
    (M : SpinConfiguration N → Fin N → ℝ) (G : SpinConfiguration N → Fin N → Fin N → ℝ) : Prop where
  first : ∀ a : Fin N, Projects ν B (fun σ => (σ y).val a) (fun σ => M σ a)
  second : ∀ a b : Fin N, Projects ν B (fun σ => (σ y).val a * (σ y).val b) (fun σ => G σ a b)

/-- Direction comparison as a continuous test of the entries. -/
def score (δ c : ℝ) (w : Index N → ℝ) : ℝ :=
  direction δ (fun a => c * w (.inl a)) (bare fun a b => w (.inr (a,b)))

theorem continuous_score (hδ : 0 < δ) : Continuous (score (N := N) δ c) := by
  have hM : Continuous fun w : Index N → ℝ => fun a : Fin N => c * w (.inl a) :=
    continuous_pi fun a => continuous_const.mul (continuous_apply _)
  have hG : Continuous fun w : Index N → ℝ => fun a b : Fin N => w (.inr (a,b)) :=
    continuous_pi fun a => continuous_pi fun b => continuous_apply _
  exact direction_continuous hδ hM (continuous_bare.comp hG)

/-- Direction estimate in terms of the entries on the dyadic torus. -/
theorem weight_score (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : 0 < c) (hδ : 0 < δ)
    {k : ℕ} (hy : dyadicProjection k y ∉ B.image (dyadicProjection k))
    (hp : Set.InjOn (dyadicProjection k) (B : Set Site)) :
    (N.val - 1) / 2 * weight h i j y B k ≤
      ∫ σ, score δ c (fun a : Index N => seen β (dyadicProjection k) B y (continuous_entry a)
        (lookOn B σ)) ∂(torusState N β (dyadicProjection k)).toMeasure := by
  let p := dyadicProjection k
  have hs : Continuous fun σ : SpinConfiguration N => fun a : Index N =>
      seen β p B y (continuous_entry a) (lookOn B σ) :=
    continuous_pi fun a => (seen β p B y (continuous_entry a)).continuous.comp (continuous_lookOn B)
  have ht : Continuous fun σ : SpinConfiguration N => score δ c (fun a : Index N =>
      seen β p B y (continuous_entry a) (lookOn B σ)) := (continuous_score hδ).comp hs
  rw [Far.Domination.integral_torus ht]
  refine (weight_direction h hij hc hδ y B k hy).trans_eq ?_
  refine congrArg _ (funext fun η => ?_)
  unfold score
  refine congrArg₂ (direction δ) (funext fun a => ?_) (congrArg bare (funext fun a => funext fun b => ?_))
  · dsimp only [p]
    rw [seen_look _ hp, magnet]
    have he : coord (pole a) (dyadicProjection k y) = fun σ : DyadicTorus k → Spin N =>
        (σ (dyadicProjection k y)).val a := funext fun _ => inner_axis _ _
    rw [he]
    rfl
  · dsimp only [p]
    rw [seen_look _ hp, second]
    simp only [coord, inner_axis]
    rfl

/-- It suffices to estimate the limit predictions against each other. -/
theorem transfer (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hc : 0 < c) (hδ : 0 < δ)
    (hy : y ∉ B) {C : ℝ} (hC : ∀ M G, Response ν B y M G →
      ∫ σ, direction δ (fun a => c * M σ a) (bare (G σ)) ∂ν.toMeasure < C) :
    ∀ᶠ k in atTop, (N.val - 1) / 2 * weight h i j y B k ≤ C := by
  by_contra hn
  rw [eventually_atTop] at hn
  push Not at hn
  choose ns hns hw using hn
  have hns' : Tendsto ns atTop atTop := tendsto_atTop_mono hns tendsto_id
  obtain ⟨φ, g, hφ, hg, ht⟩ := exists_predictions h hy (f := entry (N := N))
    continuous_entry abs_entry hns'
  have hr : Response ν B y (fun σ a => g σ (.inl a)) (fun σ a b => g σ (.inr (a,b))) :=
    ⟨fun a => hg (.inl a), fun a b => hg (.inr (a,b))⟩
  have hl := ht (score δ c) (continuous_score hδ)
  have hf := hns'.comp hφ.tendsto_atTop
  obtain ⟨n, h1, h2, h3⟩ := ((hl.eventually (gt_mem_nhds (hC _ _ hr))).and
    ((hf.eventually (eventually_off hy)).and (hf.eventually (eventually_injOn_dyadic B)))).exists
  exact (hw (φ n)).not_ge ((weight_score h hij hc hδ h2 h3).trans h1.le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
