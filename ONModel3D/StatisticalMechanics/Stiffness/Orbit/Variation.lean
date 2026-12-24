module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Tame
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Regular

/-! The variations of the half energy along smooth angles. They are weighted sums over
bonds, read the lower side only, and are bounded from the second order on. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory
open PhaseDiagram (LatticeBond)
open PhaseDiagram.Infrared (Generator difference)
open Joint (bondWeight slope sampleNorm angle bondSum)
open Markov (level lower)
open CenterPlane (observed)
open QuantumFieldTheory.SpinField.OrderedPhase (Scale sampleConstant sampleConstant_pos)
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β K : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {r : Scale} {b g : RealTest} {P : Finset LatticeBond}

/-- The weights after one more variation. -/
def next (k : ℕ) (a : Site →₀ ℝ) (c : LatticeBond → ℝ) (e : LatticeBond) : ℝ :=
  slopeSign k * (c e * difference a e)

theorem abs_next (k : ℕ) (a : Site →₀ ℝ) (c : LatticeBond → ℝ) (e : LatticeBond) :
    |next k a c e| = |c e| * |difference a e| := by
  rw [next, abs_mul, abs_mul, slopeSign]
  split_ifs <;> simp

/-- The first variation of the half energy. -/
def first (β : ℝ) (B : Generator N) (P : Finset LatticeBond) (a : Site →₀ ℝ) :
    SpinConfiguration N → ℝ := bondTotal B 1 P (next 0 a fun e => β * share e)

/-- The variation of `first` along the angles `a'`. -/
def second (β : ℝ) (B : Generator N) (P : Finset LatticeBond) (a a' : Site →₀ ℝ) :
    SpinConfiguration N → ℝ := bondTotal B 2 P (next 1 a' (next 0 a fun e => β * share e))

/-- The variation of `second` along the angles `a'`. -/
def third (β : ℝ) (B : Generator N) (P : Finset LatticeBond) (a a' : Site →₀ ℝ) :
    SpinConfiguration N → ℝ :=
  bondTotal B 3 P (next 2 a' (next 1 a' (next 0 a fun e => β * share e)))

theorem bondTotal_one (hT : T.adjoint = -T) (β : ℝ) (P : Finset LatticeBond) (w : LatticeBond → ℝ)
    (σ : SpinConfiguration N) :
    bondTotal (Ward.generator T hT) 1 P (fun e => β * w e) σ = -bondSum β T P w σ := by
  rw [bondTotal, bondSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h := Ward.skew_inner hT (σ e.1).val (σ (target e)).val
  change β * w e * ⟪(σ e.1).val, T (σ (target e)).val⟫_ℝ =
    -(w e * (β * ⟪T (σ e.1).val, (σ (target e)).val⟫_ℝ))
  rw [h]
  ring

theorem first_eq (hT : T.adjoint = -T) (r : Scale) (hb : HasCompactSupport (⇑b)) (P)
    (σ : SpinConfiguration N) : first β (Ward.generator T hT) P (angle r b hb) σ =
      -bondSum β T P (halfWeight r b) σ := by
  rw [← bondTotal_one hT]
  refine bondTotal_congr (fun e _ => ?_) 1 σ
  rw [next, difference_angle, halfWeight, slopeSign]
  norm_num
  ring

/-- Sums over the lower side read the lower side only. -/
theorem dependsOn_total (B : Generator N) (k : ℕ) {c : LatticeBond → ℝ}
    (hc : ∀ e, share e = 0 → c e = 0) : DependsOn (bondTotal B k P c) (lower 0 0) := by
  intro σ τ h
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : share e = 0
  · rw [hc e he, zero_mul, zero_mul]
  · obtain ⟨h1, h2⟩ := share_lower he
    have h3 : bondRead B k e σ = bondRead B k e τ := by
      match k with
      | 0 | 1 | 2 | _ + 3 => simp only [bondRead, h _ h1, h _ h2]
    rw [h3]

theorem dependsOn_first (B : Generator N) (a : Site →₀ ℝ) :
    DependsOn (first β B P a) (lower 0 0) :=
  dependsOn_total B 1 fun e he => by simp [next, he]

section Bound

variable (hr : IsTame r b K) (hb : HasCompactSupport (⇑b))
include hr

theorem IsTame.half_single (p : LatticeBond) : |halfWeight r b p| ≤ K * tick r :=
  (abs_halfWeight_le r b p).trans (hr.single p)

theorem IsTame.half_square (P : Finset LatticeBond) : ∑ p ∈ P, halfWeight r b p ^ 2 ≤ K :=
  (Finset.sum_le_sum fun p _ => by
    rw [← sq_abs, ← sq_abs (bondWeight _ _ _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_halfWeight_le r b p) 2).trans (hr.square P)

theorem IsTame.half_total (P : Finset LatticeBond) : tick r * ∑ p ∈ P, |halfWeight r b p| ≤ K :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => abs_halfWeight_le r b p)
    (tick_pos r).le).trans (hr.total P)

/-- All variations along tame angles are bounded. -/
theorem IsTame.total_two (hβ : 0 < β)
    (hg : ∀ P : Finset LatticeBond, ∑ p ∈ P, bondWeight r (slope r g) p ^ 2 ≤ K)
    (hg' : HasCompactSupport (⇑g))
    (B : Generator N) {c : LatticeBond → ℝ} (hc : ∀ e, |c e| ≤ β) (P : Finset LatticeBond)
    (σ : SpinConfiguration N) :
    |bondTotal B 2 P (next 1 (angle r b hb) (next 0 (angle r g hg') c)) σ| ≤ bondBound B * (β * K) ∧
      |bondTotal B 3 P (next 2 (angle r b hb) (next 1 (angle r b hb)
        (next 0 (angle r g hg') c))) σ| ≤ bondBound B * (β * K) := by
  have h1 : ∑ e ∈ P, |bondWeight r (slope r g) e| * |bondWeight r (slope r b) e| ≤ K := by
    have h2 : ∑ e ∈ P, |bondWeight r (slope r g) e| * |bondWeight r (slope r b) e| ≤
        ∑ e ∈ P, (bondWeight r (slope r g) e ^ 2 / 2 + bondWeight r (slope r b) e ^ 2 / 2) :=
      Finset.sum_le_sum fun e _ => by
        nlinarith [sq_nonneg (|bondWeight r (slope r g) e| - |bondWeight r (slope r b) e|),
          sq_abs (bondWeight r (slope r g) e), sq_abs (bondWeight r (slope r b) e)]
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div] at h2
    linarith [hr.square P, hg P]
  have h3 : ∑ e ∈ P, |next 1 (angle r b hb) (next 0 (angle r g hg') c) e| ≤ β * K := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hβ.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [abs_next, abs_next, difference_angle, difference_angle, abs_neg, abs_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc e) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hB := (bondBound_pos B).le
  refine ⟨(abs_bondTotal_le 2 P _ σ).trans (mul_le_mul_of_nonneg_left h3 hB),
    (abs_bondTotal_le 3 P _ σ).trans (mul_le_mul_of_nonneg_left (le_trans ?_ h3) hB)⟩
  refine Finset.sum_le_sum fun e _ => ?_
  rw [abs_next, difference_angle, abs_neg]
  exact mul_le_of_le_one_right (abs_nonneg _) ((hr.single e).trans hr.small)

theorem IsTame.regular (hβ : 0 < β) (B : Generator N) {c : LatticeBond → ℝ} (hc : ∀ e, |c e| ≤ β)
    (P : Finset LatticeBond) : IsRegular (rotation B (angle r b hb)) (bondTotal B 0 P c)
      (bondTotal B 1 P (next 0 (angle r b hb) c))
      (bondTotal B 2 P (next 1 (angle r b hb) (next 0 (angle r b hb) c)))
      (bondTotal B 3 P (next 2 (angle r b hb) (next 1 (angle r b hb) (next 0 (angle r b hb) c))))
      (bondBound B * (β * K)) :=
  ⟨hasSlope_bondTotal (by norm_num) P _, hasSlope_bondTotal (by norm_num) P _,
    hasSlope_bondTotal (by norm_num) P _, fun σ => (hr.total_two hb hβ hr.square hb B hc P σ).1,
    fun σ => (hr.total_two hb hβ hr.square hb B hc P σ).2⟩

end Bound

theorem abs_share_le (hβ : 0 < β) (e : LatticeBond) : |β * share e| ≤ β := by
  rw [abs_mul, abs_of_pos hβ, abs_of_nonneg (share_nonneg e)]
  exact mul_le_of_le_one_right hβ.le (share_le_one e)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
