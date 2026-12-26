module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Parameter
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Optimum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Uniform
import Mathlib.Tactic

/-! The upper estimate for hits on solid boxes, plateau/hit.md (1). Volumes
are sent to infinity at fixed radius. The conclusion is uniform in the
translation of the box together with its root and in the covered subset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter Function MeasureTheory Set
open Far.Domination (link lookOn continuous_lookOn tendsto_mean tendsto_reading)
open scoped Topology BoundedContinuousFunction

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {y : Site}
  {M : SpinConfiguration N → Fin N → ℝ} {G : SpinConfiguration N → Fin N → Fin N → ℝ}
  {δ c : ℝ} {i j : Fin N}

open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Far (square square_nonneg)
open scoped ComplexConjugate

variable {X Y : SpinConfiguration N → ℂ} {a b : ℝ}

open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner point)

variable {l u : Fin 3 → ℝ} {ψ f : Space → ℝ} {L R : ℕ}

open Chain (sample newton)
open Duration (Window)

open Chain (coefficient)
open Metric

variable {w : Window} {p : ℕ}

variable {v r : ℝ}

open Weight (orders)

variable {m E A C η : ℝ} {l₀ u₀ : Fin 3 → ℝ}

section Limit

variable (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
  (hq : Combine.Quadratic ν) (hr : Chain.IsFree i j ν)
include hN h hij hq hr

theorem prediction_estimate (q : Parameter m E A C η) (hm : 0 < m) (hmE : m ≤ E)
    (ha : ∀ᶠ R in atTop, 0 < coefficient i j ν R ∧ coefficient i j ν R ≤ A)
    (hC : ∀ᶠ R : ℕ in atTop, ∀ (B : Finset Site), (∀ s ∈ B, point R s ∈ rect l u) →
      ∀ X, Reads ν B (label i j ν R) X → square ν X ≤ C)
    (ht : Trial l u ψ) (hu : cost ψ ≤ m + q.ε) (hf : IsWindow (rect l u) f)
    (he : newton f 0 = pair f f) (hl : m - q.ε ≤ pair f f) (hv : pair f f ≤ cost ψ)
    (hL : 1 ≤ L) (hs : tsupport f ⊆ ball 0 L) :
    ∀ᶠ R : ℕ in atTop, ∀ (B : Finset Site), (∀ s ∈ B, point R s ∈ rect l u) →
      (sample R L f).support ⊆ B → ∀ Y D, Reads ν B (root i j ν R) Y →
      Reads ν B (label i j ν R) D → (∫ σ, planar (q.s ^ 2) (Y σ) (D σ) ∂ν.toMeasure) <
        coefficient i j ν R * E + η := by
  have hp : 0 < pair f f := by linarith [q.small]
  have ho : (0 : Space) ∉ tsupport f := fun hx => ht.off (hf.inside hx)
  have ht₁ := substitute_limit hN h hij hq hr hf.smooth.continuous hL hs ho hp rfl he q.P
  have ht₂ := residual_limit hN h hij hq hr hf.smooth.continuous hL hs hp rfl q.P
  have hτ := sq_pos_of_pos q.positive
  filter_upwards [ha, hC,
    approximation hN h hij hq ht hf.smooth.continuous hL hs q.precision,
    ht₁.eventually_le_const (lt_add_of_pos_right _ hτ),
    ht₂.eventually_le_const (show 1 + orders (penalty q.P) < 12 * q.τ ^ 2 by
      linarith [q.polynomial]),
    allowance_le hN h hij hq hr hf.smooth.continuous hL hs hp rfl q.P]
    with R hα hD hW hG hF hH B hB hS Y D hY hX
  refine (error_bound hX hY.continuous hS q.P (pair f f) q.regular q.positive).trans_lt
    (q.estimate hm hmE hα.1 hα.2 hl (hv.trans hu) hG (hD B hB _ hX) ?_ hF hH)
  refine (hW B hB hS _ hY).trans ?_
  linarith

/-- Bound for every finite subset in the given box by the minimum energy.
The bridge has the mass `2 / N`, hence the prefactor in probability units
is `N / 2` times the coefficient. -/
theorem box_minimum (hlu : ∀ a, l a < u a) (ht : Trial l u ψ) (hη : 0 < η) :
    ∀ᶠ R : ℕ in atTop, ∀ (x : Site) (S : Finset Site), (∀ s ∈ S, point R (s - x) ∈ rect l u) →
      ∀ᶠ k in atTop, weight h i j x S k / double i j ν R ≤ coefficient i j ν R * minimum l u + η := by
  have hm := minimum_pos hN h hij hq hlu ht
  obtain ⟨O, hO, hB, hy, -⟩ := ht.region
  obtain ⟨r, hr₀, hu⟩ := extend_rect (fun a => (hlu a).le) hO hB
  have ho : (0 : Space) ∉ rect (fun a => l a - r) (fun a => u a + r) :=
    fun hx => hy (subset_closure (hu hx))
  obtain ⟨C, -, hC⟩ := double_bounded h hr hij ho
  obtain ⟨a, A, hA, hα⟩ := hr.positive h hij
  obtain ⟨q⟩ := exists_parameter hm (minimum l u) A C hη
  obtain ⟨l', u', g, f, h₁, h₂, hg, hf, he, hl, hv, hgc⟩ :=
    optimum hN h hij hq hlu ht (inside_extend l u hr₀) q.precision q.small
  obtain ⟨L, hL, hs⟩ := exists_box_level (hf.compact (compact_rect _ _).isBounded)
  have ha : ∀ᶠ R in atTop, 0 < coefficient i j ν R ∧ coefficient i j ν R ≤ A :=
    hα.mono fun _ h => ⟨hA.trans_le h.1, h.2⟩
  have hC' : ∀ᶠ R : ℕ in atTop, ∀ (B : Finset Site), (∀ s ∈ B, point R s ∈ rect l' u') →
      ∀ X, Reads ν B (label i j ν R) X → square ν X ≤ C :=
    hC.mono fun R hR B hB => hR B fun s hs => h₂ (hB s hs)
  filter_upwards [prediction_estimate hN h hij hq hr q hm le_rfl ha hC' hg hgc hf he hl hv hL hs]
    with R hR x S hS
  let B := S.image (· - x) ∪ (sample R L f).support
  have hSB (s : Site) (hs : s ∈ S) : s - x ∈ B :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem (fun z => z - x) hs)
  have hB' (s) (hs : s ∈ B) : point R s ∈ rect l' u' := by
    rcases Finset.mem_union.mp hs with h1 | h1
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h1
      exact h₁ (hS t ht)
    · exact hf.inside (Chain.sample_support h1).2
  have hzero : point R 0 = 0 := by ext; simp [Tensor.point_apply]
  have h0 : 0 ∉ B := fun h0 => hg.off (hzero ▸ hB' 0 h0)
  have hpos := Growth.axial_pos h hij R
  refine transfer_plane h hij (by positivity : 0 < (√(axial i j ν R))⁻¹)
    (sq_pos_of_pos q.regular) h0 (Growth.double_pos h hij R) (fun M G hMG => ?_) x hSB
  simp only [Complex.ofReal_inv, ← div_eq_inv_mul]
  exact hR B hB' Finset.subset_union_right _ _ ((hMG.magnetic i j).div _)
    ((hMG.quadratic i j).div _)

/-- The upper bound by any extension of the Newton potential near the box. -/
theorem box_bound : BoxBound h i j := by
  intro l u hlu ψ ht η hη
  obtain ⟨a, _, ha, hα⟩ := hr.positive h hij
  filter_upwards [box_minimum hN h hij hq hr hlu ht hη, hα] with R hR h1 x S hS
  filter_upwards [hR x S hS] with k hk
  exact hk.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (minimum_le ht) (ha.le.trans h1.1)) _)

/-- The upper bound used when counting the circles hitting a tube. -/
theorem tube_bound : TubeBound h i j := tube_of_box (hr.positive h hij) (box_bound hN h hij hq hr)

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
