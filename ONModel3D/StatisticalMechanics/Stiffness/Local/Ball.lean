module

public import ONModel3D.StatisticalMechanics.Stiffness.Local.Turn
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-! The local approximation of a conditional expectation given the environment,
continuity/scalar-variance/field.md (1). Positive signs of both colours outside
the sites at distance at most `R` from the sites which a function reads give a
function of the environment in the next larger neighbourhood. The mean error is
a stretched exponential of `R`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local

open Filter MeasureTheory
open Mark (Axes)
open Color (amplitude cover covered paint quench)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical InnerProductSpace Topology

variable {N : ℕ+} {β s C c : ℝ} {E : Axes N}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {A Λ : Finset Site}
  {F : SpinConfiguration N → ℝ}

/-- The sites at distance at most `R` from a finite set. -/
def ball (A : Finset Site) (R : ℕ) : Finset Site := A.biUnion fun x => move x (box R)

theorem mem_box_iff (x : Site) (R : ℕ) : x ∈ box R ↔ dist x 0 ≤ R := by
  rw [Pressure.box_mem_iff, dist_pi_le_iff (Nat.cast_nonneg R)]
  refine forall_congr' fun j => ?_
  rw [Pi.zero_apply, Int.dist_eq, Int.cast_zero, sub_zero, ← Int.cast_abs]
  rw [show ((|x j| : ℤ) : ℝ) ≤ (R : ℝ) ↔ |x j| ≤ (R : ℤ) by exact_mod_cast Iff.rfl, abs_le]

theorem mem_ball {R : ℕ} {z : Site} : z ∈ ball A R ↔ ∃ x ∈ A, dist x z ≤ R := by
  simp only [ball, Finset.mem_biUnion]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  have h : z = x + (z - x) := (add_sub_cancel x z).symm
  rw [show z ∈ move x (box R) ↔ z - x ∈ box R by conv_lhs => rw [h, mem_move], mem_box_iff,
    dist_comm x z, dist_eq_norm, dist_eq_norm, sub_zero]

theorem subset_ball (A : Finset Site) (R : ℕ) : A ⊆ ball A R := fun x hx =>
  mem_ball.mpr ⟨x, hx, by rw [dist_self]; exact Nat.cast_nonneg R⟩

theorem card_ball_le (A : Finset Site) (R : ℕ) : (ball A R).card ≤ A.card * (2 * R + 1) ^ 3 := by
  refine Finset.card_biUnion_le_card_mul _ _ _ fun x _ => ?_
  rw [move, Finset.card_map, Pressure.box_card]

theorem layer_ball (A : Finset Site) (R : ℕ) : layer (ball A R) ⊆ ball A (R + 1) := by
  intro z hz
  have hz' := (Finset.mem_sdiff.mp hz).1
  have hstep {e : LatticeBond} : dist e.1 (target e) ≤ 1 :=
    dist_star (Finset.mem_insert_of_mem (Directional.mem_adjacent.mpr ⟨e.2, .inl rfl⟩))
  have hone {x w z : Site} (h1 : dist x w ≤ R) (h2 : dist w z ≤ 1) :
      dist x z ≤ (R + 1 : ℕ) := by
    push_cast
    linarith [dist_triangle x w z]
  rcases Finset.mem_union.mp hz' with h | h
  · obtain ⟨x, hx, h⟩ := mem_ball.mp h
    exact mem_ball.mpr ⟨x, hx, h.trans (by push_cast; linarith)⟩
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      rcases mem_incident.mp he with h1 | h1
      · obtain ⟨x, hx, h1⟩ := mem_ball.mp h1
        exact mem_ball.mpr ⟨x, hx, h1.trans (by push_cast; linarith)⟩
      · obtain ⟨x, hx, h1⟩ := mem_ball.mp h1
        exact mem_ball.mpr ⟨x, hx, hone h1 (by rw [dist_comm]; exact hstep)⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      rcases mem_incident.mp he with h1 | h1
      · obtain ⟨x, hx, h1⟩ := mem_ball.mp h1
        exact mem_ball.mpr ⟨x, hx, hone h1 hstep⟩
      · obtain ⟨x, hx, h1⟩ := mem_ball.mp h1
        exact mem_ball.mpr ⟨x, hx, h1.trans (by push_cast; linarith)⟩

theorem layer_far {R : ℕ} {x z : Site} (hx : x ∈ A) (hz : z ∈ layer (ball A R)) :
    (R : ℝ) ≤ dist x z :=
  le_of_not_ge fun h => (Finset.mem_sdiff.mp hz).2 (mem_ball.mpr ⟨x, hx, h⟩)

/-- The number of sites of a ball is absorbed by half of the rate. -/
theorem exists_volume (hc : 0 < c) : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℕ,
    (2 * (R + 1 : ℕ) + 1 : ℝ) ^ 3 * profile c R ≤ K * profile (c / 2) R := by
  let a := (2 / c) ^ 12 * (Nat.factorial 12 : ℝ)
  have ha : 0 ≤ a := by positivity
  refine ⟨125 * a + 27, by positivity, fun R => ?_⟩
  let y := c / 2 * (R : ℝ) ^ (1/4 : ℝ)
  have hR := Nat.cast_nonneg (α := ℝ) R
  have hy : 0 ≤ y := by positivity
  have h1 : (R : ℝ) ^ 3 ≤ a * Real.exp y := by
    have h2 := Real.pow_div_factorial_le_exp y hy 12
    rw [div_le_iff₀ (by positivity)] at h2
    have h3 : ((R : ℝ) ^ (1/4 : ℝ)) ^ 12 = (R : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hR, ← Real.rpow_natCast]
      norm_num
    have h4 : (R : ℝ) ^ 3 = (2 / c) ^ 12 * y ^ 12 := by
      simp only [y]
      rw [mul_pow, h3, ← mul_assoc, ← mul_pow, div_mul_div_comm, mul_comm 2 c,
        div_self (by positivity), one_pow, one_mul]
    rw [h4]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    simp only [a]
    ring
  have h5 : (1 : ℝ) ≤ Real.exp y := Real.one_le_exp hy
  have h6 : (2 * (R + 1 : ℕ) + 1 : ℝ) ^ 3 ≤ 125 * (R : ℝ) ^ 3 + 27 := by
    rcases Nat.eq_zero_or_pos R with rfl | hp
    · norm_num
    · have h7 : (1 : ℝ) ≤ R := by exact_mod_cast hp
      push_cast
      nlinarith [mul_nonneg hR (sub_nonneg.mpr h7),
        mul_nonneg (mul_nonneg hR hR) (sub_nonneg.mpr h7)]
  have h8 : profile c R * Real.exp y = profile (c / 2) R := by
    rw [profile, profile, ← Real.exp_add]
    congr 1
    simp only [y]
    ring
  have h9 : (2 * (R + 1 : ℕ) + 1 : ℝ) ^ 3 ≤ (125 * a + 27) * Real.exp y := by
    linarith
  refine (mul_le_mul_of_nonneg_right h9 (profile_pos c R).le).trans_eq ?_
  rw [← h8]
  ring

/-- The approximation only reads the environment near the region. -/
theorem quenchIn_congr (hF : DependsOn F (A : Set Site)) (hA : A ⊆ Λ)
    {σ τ : SpinConfiguration N} (h : ∀ x ∈ neighborhood Λ, cover E σ x = cover E τ x) :
    quenchIn β s E (some Λ) F σ = quenchIn β s E (some Λ) F τ := by
  have h1 := Cut.Slope.dependsOn_pair (β := β) (s := s) (E := E) (A := A) (Λ := Λ)
    (f := fun η p => F (paint E p.1 p.2 η)) (S := (neighborhood Λ : Set Site))
    (fun η => Cut.Slope.reads_paint hF η) (fun p η ζ h => hF fun x hx => by
      simp only [paint, h x (Finset.mem_coe.mpr (subset_neighborhood Λ (hA hx)))]) subset_rfl
  have h2 := h1 (x := cover E σ) (y := cover E τ) h
  simp only [pairLaw_cover] at h2
  exact h2

/-- The local approximation, uniformly in the bounded function. -/
theorem Decays.local_approximation (h : Decays β s E ν C c) (hβ : 0 ≤ β) (hs : 0 ≤ s)
    (A : Finset Site) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : SpinConfiguration N → ℝ) (B : ℝ),
      DependsOn F (A : Set Site) → (∀ σ, |F σ| ≤ B) → ∀ R : ℕ,
        ∫ σ, |quench β s E F σ - quenchIn β s E (some (ball A R)) F σ| ∂ν.toMeasure ≤
          B * (K * profile (c / 2) R) := by
  obtain ⟨K, hK, hv⟩ := exists_volume h.rate
  have hC := h.nonneg
  refine ⟨A.card * A.card * C * K, by positivity, fun F B hF hB R => ?_⟩
  obtain ⟨σ₀⟩ : Nonempty (SpinConfiguration N) := ν.toMeasure.nonempty_of_neZero
  have h0 : 0 ≤ B := (abs_nonneg _).trans (hB σ₀)
  have h1 := h.region_le hβ hs (subset_ball A R)
    (f := fun σ p => F (paint E p.1 p.2 (cover E σ))) (r := R)
    (fun σ => Cut.Slope.reads_paint hF _) (fun σ p => hB _) (Nat.cast_nonneg R)
    fun x hx z hz => layer_far hx hz
  rw [quench_eq hF]
  simp only [abs_sub_comm (quenchIn β s E none F _)]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ h0)
  have h2 : ((layer (ball A R)).card : ℝ) ≤ A.card * (2 * (R + 1 : ℕ) + 1 : ℝ) ^ 3 := by
    exact_mod_cast (Finset.card_le_card (layer_ball A R)).trans (card_ball_le A (R + 1))
  have hP := profile_pos c R
  calc (A.card : ℝ) * (layer (ball A R)).card * (C * profile c R) ≤
      A.card * (A.card * (2 * (R + 1 : ℕ) + 1 : ℝ) ^ 3) * (C * profile c R) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
          (by positivity)
    _ = A.card * A.card * C * ((2 * (R + 1 : ℕ) + 1 : ℝ) ^ 3 * profile c R) := by ring
    _ ≤ A.card * A.card * C * (K * profile (c / 2) R) :=
        mul_le_mul_of_nonneg_left (hv R) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Local
end
