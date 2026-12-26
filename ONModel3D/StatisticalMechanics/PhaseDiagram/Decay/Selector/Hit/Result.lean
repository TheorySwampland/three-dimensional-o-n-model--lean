module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Bound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Wick
import Mathlib.Tactic

/-! The Brownian upper estimate for a moving root and a fixed closed box,
plateau/hit.md (1), and the uniform bound for the thin tubes of the selector.
The energy is expressed by the infimum over smooth extensions at the origin
after recentering. The lattice coefficient is retained up to the last limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit

open Filter MeasureTheory Set
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (point corner)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {i j : Fin N} {l u : Fin 3 → ℝ} {y : Space}

/-- The variational capacity for the Newton potential of the root `y`. -/
def capacity (l u : Fin 3 → ℝ) (y : Space) : ℝ :=
  minimum (fun a => l a - y a) (fun a => u a - y a)

/-- The probability of spending a positive amount of time in the set, using
the total mass of the bridge at the root as the normalization. -/
def chance (h : Threshold.BoundaryState β ν) (i j : Fin N) (x : Site) (S : Finset Site) (k : ℕ) : ℝ :=
  let p := dyadicProjection k
  weight h i j x S k / (Circle.path Prod.fst (torusTarget p) (Circle.strength h k) i j (p x) (p x)).real
    univ

theorem trial_exists (hlu : ∀ a, l a < u a) (ho : (0 : Space) ∉ rect l u) : ∃ ψ, Trial l u ψ := by
  have hopen : IsOpen ({0}ᶜ : Set Space) := isClosed_singleton.isOpen_compl
  obtain ⟨r, hr, hs⟩ := extend_rect (fun a => (hlu a).le) hopen (fun _ hx he => ho (he ▸ hx))
  obtain ⟨ψ, O, _, hO, hB, hd, hc, h0, he, -⟩ := dual_box (inside_extend l u hr)
    (y := 0) (fun hx => hs hx rfl) one_pos
  exact ⟨ψ, hd, hc, O, hO, hB, h0, he⟩

theorem near_root (hlu : ∀ a, l a < u a) (hy : y ∉ rect l u) {η : ℝ} (hη : 0 < η) :
    ∃ (r : ℝ) (l' u' : Fin 3 → ℝ) (ψ : Space → ℝ), 0 < r ∧ (∀ a, l' a < u' a) ∧
      Trial l' u' ψ ∧ cost ψ < capacity l u y + η ∧
        ∀ z : Space, ‖z - y‖ < r → ∀ w ∈ rect l u, w - z ∈ rect l' u' := by
  let a (k) := l k - y k
  let b (k) := u k - y k
  have hab (k) : a k < b k := by dsimp only [a, b]; linarith [hlu k]
  have ho : (0 : Space) ∉ rect a b := by
    intro hx
    apply hy
    intro k
    have h1 := hx k
    simp only [a, b, PiLp.zero_apply] at h1
    constructor <;> linarith
  obtain ⟨φ, ht⟩ := trial_exists hab ho
  have hne : (cost '' {ψ | Trial a b ψ}).Nonempty := ⟨_, φ, ht, rfl⟩
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, he⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hη)
  change Trial a b ψ at hψ
  obtain ⟨O, hO, hB, h0, hh⟩ := hψ.region
  obtain ⟨r, hr, hs⟩ := extend_rect (fun k => (hab k).le) hO hB
  refine ⟨r, fun k => a k - r, fun k => b k + r, ψ, hr, fun k => by linarith [hab k],
    ⟨hψ.smooth, hψ.compact, O, hO, hs, h0, hh⟩, he, fun z hz w hw k => ?_⟩
  have hk := (PiLp.norm_apply_le (z - y) k).trans_lt hz
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at hk
  rw [PiLp.sub_apply]
  simp only [a,b]
  constructor <;> linarith [hw k]

section Limit

variable (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
  (hq : Combine.Quadratic ν)
include hN h hij hq

/-- The hit probability bound near any fixed point outside the box, in the
order volume, radius. The radius threshold and neighbourhood work for all
root sites in that neighbourhood. -/
theorem hit_near (hlu : ∀ a, l a < u a) (hy : y ∉ rect l u) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ R : ℕ in atTop, ∀ x : Site, ‖point R x - y‖ < r →
      ∀ S : Finset Site, (∀ s ∈ S, point R s ∈ rect l u) → ∀ᶠ k in atTop,
        chance h i j x S k / double i j ν R ≤
          (N.val : ℝ) / 2 * Chain.coefficient i j ν R * capacity l u y + ε := by
  have hr : Chain.IsFree i j ν := ⟨Frame.newtonian hN h hij hq, Frame.wick hN h hij hq⟩
  obtain ⟨a, A, ha, hα⟩ := hr.positive h hij
  have hA : 0 < A := by obtain ⟨_, h1, h2⟩ := hα.exists; exact ha.trans_le (h1.trans h2)
  have hn : 0 < (N.val : ℝ) := by exact_mod_cast N.pos
  obtain ⟨r, l', u', ψ, hr₀, h1, ht, hE, hB⟩ := near_root hlu hy
    (show 0 < ε / N.val / A by positivity)
  refine ⟨r, hr₀, ?_⟩
  filter_upwards [box_bound hN h hij hq hr l' u' h1 ψ ht _ (show 0 < ε / N.val by positivity), hα]
    with R hR hαR x hx S hS
  have hs (s : Site) (hs : s ∈ S) : point R (s - x) ∈ rect l' u' := by
    rw [Tensor.point_sub]
    exact hB _ hx _ (hS s hs)
  filter_upwards [hR x S hs] with k hk
  have h2 := mul_le_mul_of_nonneg_left hE.le (ha.le.trans hαR.1)
  have h3 := mul_le_mul_of_nonneg_right hαR.2 (show 0 ≤ ε / N.val / A by positivity)
  rw [mul_div_cancel₀ _ hA.ne'] at h3
  have h4 : weight h i j x S k / double i j ν R ≤
      Chain.coefficient i j ν R * capacity l u y + 2 * (ε / N.val) := by linarith
  dsimp only [chance]
  rw [path_mass hij]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h4
    (show 0 ≤ (N.val : ℝ) / 2 by positivity)).trans_eq ?_)
  · simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  · field_simp

/-- The moving-root form of (1). -/
theorem hit (hlu : ∀ a, l a < u a) (hy : y ∉ rect l u) {x : ℕ → Site}
    (hx : Tendsto (fun R => point R (x R)) atTop (𝓝 y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ S : Finset Site, (∀ s ∈ S, point R s ∈ rect l u) → ∀ᶠ k in atTop,
      chance h i j (x R) S k / double i j ν R ≤
        (N.val : ℝ) / 2 * Chain.coefficient i j ν R * capacity l u y + ε := by
  obtain ⟨r, hr, h1⟩ := hit_near hN h hij hq hlu hy hε
  filter_upwards [h1, (tendsto_iff_norm_sub_tendsto_zero.mp hx).eventually_lt_const hr] with R hR h2
  exact hR _ h2

/-- The uniform estimate requested by the selector, in bridge units. -/
theorem tube : TubeBound h i j :=
  tube_bound hN h hij hq ⟨Frame.newtonian hN h hij hq, Frame.wick hN h hij hq⟩

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
