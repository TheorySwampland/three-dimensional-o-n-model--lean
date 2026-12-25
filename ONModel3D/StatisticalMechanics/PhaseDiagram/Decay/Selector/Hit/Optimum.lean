module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Approximation
import Mathlib.Tactic

/-! Choose an almost optimal test with a slightly larger observed box, and use
the dual bound to choose an interior magnetic window. Its amplitude is fixed so
that the variance and the response agree. This is the lower half of the prediction
argument in plateau/hit.md, with the origin as source. -/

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

theorem interior_reading (h : ∀ a, l a < u a) (ho : (0 : Space) ∉ rect l u) :
    ∃ f, IsWindow (rect l u) f ∧ 0 < newton f 0 := by
  let z : Space := WithLp.toLp 2 (fun a => (l a + u a) / 2)
  have hz : z ∈ interior (rect l u) := mem_interior_rect fun a => by
    change l a < (l a + u a) / 2 ∧ (l a + u a) / 2 < u a
    constructor <;> linarith [h a]
  have hz0 : z ≠ 0 := fun he => ho (he ▸ interior_subset hz)
  obtain ⟨r, hr, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  let d := min r ‖z‖ / 2
  have hd : 0 < d := half_pos (lt_min hr (norm_pos_iff.mpr hz0))
  have hdz : 3 / 2 * d < ‖z‖ := by
    dsimp only [d]
    linarith [min_le_right r ‖z‖, norm_pos_iff.mpr hz0]
  refine ⟨fun x => density d (x - z), ⟨((contDiff_density _).of_le (by norm_num)).comp
    (contDiff_id.sub contDiff_const), ?_⟩, ?_⟩
  · refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans hB
    rw [mem_closedBall_iff_norm]
    by_contra! hn
    exact hx (density_zero hd (by dsimp only [d]; linarith [min_le_left r ‖z‖]))
  · rw [newton_translate, newton_density hd (by simpa using hdz), zero_sub, norm_neg]
    exact inv_pos.mpr (norm_pos_iff.mpr hz0)

theorem newton_scale (f : Space → ℝ) (t : ℝ) (y : Space) :
    newton (fun x => t * f x) y = t * newton f y := by
  simp only [newton, mul_assoc, integral_const_mul]

theorem pair_scale (f : Space → ℝ) (t : ℝ) :
    pair (fun x => t * f x) (fun x => t * f x) = t ^ 2 * pair f f := by
  simp only [pair, newton_scale, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by dsimp only; ring)

theorem normalize {B : Set Space} (hf : IsWindow B f) (hp : 0 < pair f f) :
    ∃ g, IsWindow B g ∧ newton g 0 = pair g g ∧ 2 * newton f 0 - pair f f ≤ pair g g := by
  let t := newton f 0 / pair f f
  refine ⟨fun x => t * f x, ⟨contDiff_const.mul hf.smooth,
    (tsupport_mul_subset_right (f := fun _ => t) (g := f)).trans hf.inside⟩, ?_, ?_⟩
  · rw [newton_scale, pair_scale]
    dsimp only [t]
    field_simp
  · rw [pair_scale]
    dsimp only [t]
    field_simp
    nlinarith [sq_nonneg (newton f 0 - pair f f)]

/-- The energy infimum for smooth potentials on a neighbourhood of the box. -/
def minimum (l u : Fin 3 → ℝ) := sInf (cost '' {ψ | Trial l u ψ})

theorem minimum_le (ht : Trial l u ψ) : minimum l u ≤ cost ψ :=
  csInf_le (show BddBelow (cost '' {ψ | Trial l u ψ}) from
    ⟨0, by rintro _ ⟨g, -, rfl⟩; exact cost_nonneg _⟩) ⟨ψ, ht, rfl⟩

section Limit

variable (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
  (hq : Combine.Quadratic ν)
include hN h hij hq

theorem minimum_pos (hlu : ∀ a, l a < u a) (ht : Trial l u ψ) : 0 < minimum l u := by
  obtain ⟨f, hf, hp⟩ := interior_reading hlu ht.off
  have hv : 0 < pair f f := pos_of_mul_pos_left
    ((pow_pos hp 2).trans_le (dual_bound hN h hij hq ht hf.smooth.continuous hf.inside)) (cost_nonneg _)
  refine (div_pos (pow_pos hp 2) hv).trans_le (le_csInf ⟨_, ψ, ht, rfl⟩ ?_)
  rintro _ ⟨g, hg, rfl⟩
  rw [div_le_iff₀' hv]
  exact dual_bound hN h hij hq hg hf.smooth.continuous hf.inside

theorem optimum (hlu : ∀ a, l a < u a) (ht : Trial l u ψ) {l₀ u₀ : Fin 3 → ℝ}
    (h₀ : rect l u ⊆ interior (rect l₀ u₀)) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε < minimum l u / 2) : ∃ l' u' g f,
      rect l u ⊆ rect l' u' ∧ rect l' u' ⊆ rect l₀ u₀ ∧ Trial l' u' g ∧
        IsWindow (rect l' u') f ∧ newton f 0 = pair f f ∧
          minimum l u - ε ≤ pair f f ∧ pair f f ≤ cost g ∧ cost g ≤ minimum l u + ε := by
  have hne : (cost '' {ψ | Trial l u ψ}).Nonempty := ⟨_, ψ, ht, rfl⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, hgc⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  change Trial l u g at hg
  obtain ⟨O, hO, ho, hy, he⟩ := hg.region
  obtain ⟨r, hr, hr'⟩ := extend_rect (fun a => (hlu a).le) (hO.inter isOpen_interior)
    (subset_inter ho h₀)
  let l' (a) := l a - r
  let u' (a) := u a + r
  have ht' : Trial l' u' g :=
    ⟨hg.smooth, hg.compact, O, hO, fun _ hx => (hr' hx).1, hy, he⟩
  have h1 := inside_extend l u hr
  obtain ⟨φ, W, f, hW, hB, hφ, hc, h0, he', -, hf, hs, hv⟩ := dual_box h1 ht'.off hε
  have h2 := minimum_le (ψ := φ) (l := l) (u := u) ⟨hφ, hc, W, hW, hB, h0, he'⟩
  change cost φ ≤ 2 * newton f 0 - pair f f + ε at hv
  have hfw : IsWindow (rect l' u') f := ⟨hf, hs.trans interior_subset⟩
  have hf0 := pair_nonneg hf (hfw.compact (compact_rect _ _).isBounded)
  have hf1 : 0 < newton f 0 := by linarith
  have hp : 0 < pair f f := pos_of_mul_pos_left
    ((pow_pos hf1 2).trans_le (dual_bound hN h hij hq ht' hf.continuous hfw.inside)) (cost_nonneg _)
  obtain ⟨w, hw, hwe, hwl⟩ := normalize hfw hp
  have hw0 : 0 < pair w w := by linarith
  have h3 := dual_bound hN h hij hq ht' hw.smooth.continuous hw.inside
  rw [hwe, sq] at h3
  exact ⟨l', u', g, w, h1.trans interior_subset, fun _ hx => interior_subset (hr' hx).2, ht', hw,
    hwe, by linarith, le_of_mul_le_mul_left h3 hw0, hgc.le⟩

end Limit

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
