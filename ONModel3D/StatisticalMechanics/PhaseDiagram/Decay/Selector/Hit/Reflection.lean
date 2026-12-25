module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Reading
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit.Rectangle
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Table
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Result
import Mathlib.Tactic

/-! The conditional double label of the root has bounded mean square after
normalization, uniformly over all finite observed sets in a separated box. This is
the reflection estimate before (4) in plateau/hit.md. -/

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

theorem rect_gap (ho : (0 : Space) ∉ rect l u) :
    ∃ (k : Fin 3) (e : ℤ) (r : ℝ), (e = 1 ∨ e = -1) ∧ 0 < r ∧ ∀ x ∈ rect l u, r ≤ e * x k := by
  simp only [rect, mem_ofPred_eq, PiLp.zero_apply] at ho
  push Not at ho
  obtain ⟨k, hk⟩ := ho
  rcases lt_or_ge 0 (l k) with hl | hl
  · exact ⟨k, 1, l k, .inl rfl, hl, fun x hx => by simpa using (hx k).1⟩
  · exact ⟨k, -1, -u k, .inr rfl, neg_pos.mpr (hk hl), fun x hx => by simpa using (hx k).2⟩

/-- A fixed rescaled mirror image of the root suffices for all large radii. -/
theorem fixed_image (ho : (0 : Space) ∉ rect l u) :
    ∃ p : Space, p ≠ 0 ∧ ∀ᶠ R : ℕ in atTop,
      ∃ (k : Fin 3) (e m : ℤ), (e = 1 ∨ e = -1) ∧ 0 ≤ m ∧
        (∀ s, point R s ∈ rect l u → m ≤ 2 * (e * s k)) ∧ Tensor.mirror k e m 0 = corner R p := by
  obtain ⟨k, e, r, he, hr, hgap⟩ := rect_gap ho
  let p : Space := EuclideanSpace.single k ((e:ℝ) * r)
  have hp : p k = (e:ℝ) * r := by simp [p]
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, PiLp.zero_apply] at hp
    rcases he with rfl | rfl <;> simp at hp <;> linarith
  refine ⟨p, hp0, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / r),
    eventually_ge_atTop 1] with R hR h1
  have hR' : (0:ℝ) < R := by exact_mod_cast h1
  have hrR := (div_le_iff₀ hr).mp hR
  let m := e * corner R p k
  have h2 : (0:ℝ) ≤ m ∧ (m:ℝ) ≤ 2 * (R * r) := by
    have h3 := Int.floor_le ((R:ℝ) * p k)
    have h4 := Int.lt_floor_add_one ((R:ℝ) * p k)
    change 0 ≤ ((e * ⌊(R:ℝ) * p k⌋ : ℤ) : ℝ) ∧ _
    dsimp only [m, corner]
    rw [hp] at h3 h4 ⊢
    rcases he with rfl | rfl <;> push_cast at * <;> constructor <;> linarith
  refine ⟨k, e, m, he, by exact_mod_cast h2.1, fun s hs => ?_, ?_⟩
  · have h3 := hgap _ hs
    rw [Tensor.point_apply, ← mul_div_assoc, le_div_iff₀ hR'] at h3
    have h4 : (m:ℝ) ≤ 2 * ((e:ℝ) * (s k : ℝ)) := by linarith [h2.2]
    exact_mod_cast h4
  · rw [Tensor.mirror, Far.mirror_zero]
    funext a
    by_cases ha : a = k
    · subst a
      simp only [Pi.single_eq_same, m]
      rcases he with rfl | rfl <;> ring
    · simp [corner, p, ha]

theorem double_projection (h : Threshold.BoundaryState β ν) {m e : ℤ} {k : Fin 3}
    (he : e = 1 ∨ e = -1) (hm : 0 ≤ m) (hB : ∀ s ∈ B, m ≤ 2 * (e * s k))
    (hX : Reads ν B (fun σ => coord i j (σ 0) ^ 2 / b) X) :
    square ν X ≤ charge i j 2 ν (Tensor.mirror k e m 0) / b ^ 2 := by
  let F (σ : SpinConfiguration N) := coord i j (σ 0) ^ 2
  have hf : Continuous F := (Growth.continuous_site i j 0).pow 2
  have h1 := Tensor.schwarz (ν := ν) (k := k) (e := e) (m := m) (Growth.reflected h).1 he
    (A := {0}) (D := B) (G := X) (Set.finite_singleton _) (by simpa using hm) B.finite_toSet
    (fun s hs => hB s hs) hf (fun σ τ hσ => by simp [F, hσ (Set.mem_singleton 0)]) hX.continuous
    (fun σ τ hσ => hX.depends fun _ hs => hσ hs)
  change pairing ν F X ^ 2 ≤ _ * _ at h1
  have h2 : (∫ σ, (F σ * conj (F (σ ∘ Tensor.mirror k e m))).re ∂ν.toMeasure) =
      charge i j 2 ν (Tensor.mirror k e m 0) := Tensor.integral_double _
  rw [h2] at h1
  have hK : 0 ≤ charge i j 2 ν (Tensor.mirror k e m 0) := by
    rw [← h2]
    refine QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.complex_nonneg
      (Growth.reflected h).1 (.axis k) (k := e * m) (Set.finite_singleton (0 : Site)) ?_ hf
      (fun σ τ hσ => by simp [F, hσ (Set.mem_singleton 0)])
    rcases he with rfl | rfl
    · exact .inl (by simpa [QFTInfra.LatticeMaximalCorrelation.Normal.axis_ht] using hm)
    · exact .inr (by simp [QFTInfra.LatticeMaximalCorrelation.Normal.axis_ht, hm])
  have h3 := h1.trans (mul_le_mul_of_nonneg_left
    (Far.echo_le_square h hX.continuous k (e * m)) hK)
  have h4 : pairing ν F X / b = square ν X := by
    rw [← pairing_div]; exact hX.self
  have h5 := div_le_div_of_nonneg_right h3 (sq_nonneg b)
  rw [← div_pow, h4, mul_div_right_comm] at h5
  rcases (square_nonneg (ν := ν) X).eq_or_lt with hz | hp
  · rw [← hz]
    exact div_nonneg hK (sq_nonneg _)
  · rw [sq] at h5
    exact le_of_mul_le_mul_right h5 hp

/-- Uniform bound first on the lattice, then for all finite observed subsets. -/
theorem double_bounded (h : Threshold.BoundaryState β ν) (hf : Chain.IsFree i j ν) (hij : i ≠ j)
    (ho : (0 : Space) ∉ rect l u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ (B : Finset Site), (∀ s ∈ B, point R s ∈ rect l u) →
      ∀ X, Reads ν B (fun σ => coord i j (σ 0) ^ 2 / double i j ν R) X → square ν X ≤ C := by
  obtain ⟨p, hp, hm⟩ := fixed_image ho
  have hw : Chain.Clear [.pole true 0, .pole false p] := by
    simp [Chain.Clear, Chain.Piece.Regular, Chain.Piece.region, hp.symm]
  obtain ⟨C, hC⟩ := (hf.bounded h hij).read hw
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [hC, hm] with R h1 h2 B hB X hX
  obtain ⟨k, e, m, he, hm0, hS, hi⟩ := h2
  refine (double_projection h he hm0 (fun s hs => hS s (hB s hs)) hX).trans ?_
  simp only [Chain.read, List.map_cons, List.map_nil, Chain.Piece.atom, Chain.corner_zero,
    Chain.mean_bare, Growth.table_double h.stationary, sub_zero] at h1
  rw [hi]
  exact (le_abs_self _).trans (h1.trans ((le_abs_self _).trans (by linarith)))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Hit
end
