module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Covariance
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Measurable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signs coupled through random amplitudes in a homogeneous field. The
overlap of two copies in a finite region is bounded by the event of a small
conditional mean and by two exponential moments,
continuity/scalar-variance/projection.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {Λ : Finset Site} {β η h s t : ℝ} {a : Site → ℝ} {U : Finset Site}

/-- The bond strengths of frozen amplitudes. -/
def bond (β : ℝ) (a : Site → ℝ) : LatticeBond → ℝ := fun e => β * (a e.1 * a (target e))

/-- The site fields of frozen amplitudes in a homogeneous field. -/
def site (η : ℝ) (a : Site → ℝ) : Site → ℝ := fun x => η * a x

/-- The law of the signs at frozen amplitudes, with positive exterior signs. -/
def law (β η : ℝ) (a : Site → ℝ) : ProbabilityMeasure (Site → Bool) :=
  state (bond β a) (site η a)

theorem bond_nonneg (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (e : LatticeBond) : 0 ≤ bond β a e :=
  mul_nonneg hβ (mul_nonneg (ha _) (ha _))

theorem site_nonneg (hη : 0 ≤ η) (ha : ∀ x, 0 ≤ a x) (x : Site) : 0 ≤ site η a x :=
  mul_nonneg hη (ha x)

/-- The sum of the signed amplitudes on a set, less a constant for each site. -/
def excess (a : Site → ℝ) (U : Finset Site) (h : ℝ) (ω : Site → Bool) : ℝ :=
  ∑ x ∈ U, (a x * sign (ω x) - h)

theorem continuous_sign (x : Site) : Continuous fun ω : Site → Bool => sign (ω x) :=
  (continuous_of_discreteTopology (f := sign)).comp (continuous_apply x)

theorem continuous_excess (a : Site → ℝ) (U : Finset Site) (h : ℝ) :
    Continuous (excess a U h) :=
  continuous_finsetSum _ fun x _ => (continuous_const.mul (continuous_sign x)).sub continuous_const

theorem abs_excess_le (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1) (U : Finset Site) (h : ℝ)
    (ω : Site → Bool) : |excess a U h ω| ≤ U.card * (1 + |h|) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul, sign_abs, mul_one, abs_of_nonneg (ha x).1]
  exact (ha x).2

/-- The conditional mean of the sum of the signed amplitudes. -/
def meanSum (β η : ℝ) (a : Site → ℝ) (U : Finset Site) (h : ℝ) : ℝ :=
  ∫ ω, excess a U h ω ∂(law β η a).toMeasure

/-- The overlap of two copies in a finite region, at fixed amplitudes. -/
theorem overlap_le (hβ : 0 ≤ β) (ha : ∀ x, a x ∈ Set.Icc (0:ℝ) 1) (hh : 0 ≤ h)
    (hs : 0 ≤ s) (hU : U.Nonempty) (Λ : Finset Site) :
    overlap Λ (bond β a) (site η a) U a ≤
      (if meanSum β η a U h ≤ -(U.card * (h/2)) then 1 else 0) +
        Real.exp (-(s * (U.card * (h/2)^2))) *
          (plus Λ (bond β a) (site η a) (fun ω => Real.exp (2*s * excess a U h ω)) *
            plus Λ (bond β a) (site η a) fun ω => Real.exp (-(2*s) * excess a U h ω)) := by
  have hJ := bond_nonneg hβ fun x => (ha x).1
  let p := chance Λ (bond β a) (site η a) fun _ => true
  let X (x : Site) (b : ↥Λ → Bool) : ℝ := a x * sign (merge (fun _ => true) b x)
  have hp : Associated p := associated_chance hJ Λ _ _
  have hX (x : Site) : Monotone (X x) := by
    intro b c hbc
    refine mul_le_mul_of_nonneg_left (sign_mono ?_) (ha x).1
    by_cases hx : x ∈ Λ
    · rw [merge_in _ _ hx, merge_in _ _ hx]
      exact hbc _
    · rw [merge_out _ _ hx, merge_out _ _ hx]
  have hb (x : Site) (b : ↥Λ → Bool) : |X x b| ≤ 1 := by
    rw [abs_mul, sign_abs, mul_one, abs_of_nonneg (ha x).1]
    exact (ha x).2
  have hn : 0 ≤ Real.exp (-(s * (U.card * (h/2)^2))) *
      (plus Λ (bond β a) (site η a) (fun ω => Real.exp (2*s * excess a U h ω)) *
        plus Λ (bond β a) (site η a) fun ω => Real.exp (-(2*s) * excess a U h ω)) :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg
      (average_nonneg hp.nonneg fun _ => (Real.exp_pos _).le)
      (average_nonneg hp.nonneg fun _ => (Real.exp_pos _).le))
  split
  next =>
    refine le_add_of_le_of_nonneg ?_ hn
    refine (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
      mul_le_of_le_one_left (mul_nonneg (hp.nonneg b) (hp.nonneg c)) ?_).trans_eq ?_
    · split <;> norm_num
    · change (∑ b, ∑ c, p b * p c) = 1
      rw [← Finset.sum_mul_sum, hp.total, one_mul]
  next hm =>
    rw [zero_add]
    have hexc (b : ↥Λ → Bool) :
        excess a U h (merge (fun _ => true) b) = (∑ x ∈ U, X x b) - U.card * h := by
      rw [excess, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hmean : U.card * (h/2) ≤ ∑ x ∈ U, average p (X x) := by
      have hmono : Monotone (excess a U h) := fun ω η h' => Finset.sum_le_sum fun x _ =>
        sub_le_sub_right (mul_le_mul_of_nonneg_left (sign_mono (h' x)) (ha x).1) _
      have hl := state_le_plus hJ (site η a) (continuous_excess a U h) hmono Λ
      have he : plus Λ (bond β a) (site η a) (excess a U h) =
          (∑ x ∈ U, average p (X x)) - U.card * h := by
        rw [plus, sample]
        simp only [hexc, sub_eq_add_neg]
        rw [average_add, average_sum, average_const hp.total]
      rw [he] at hl
      have := not_le.mp hm
      unfold meanSum law at this
      linarith only [hl, this]
    refine (hp.mismatch_le (s := s) (h := h/2) hX hb hs (by linarith only [hh]) hU
      hmean).trans (mul_le_mul_of_nonneg_left (le_of_eq ?_) (Real.exp_pos _).le)
    have hc (t : ℝ) : centered p X U t =
        Real.exp (t * (U.card * h - ∑ x ∈ U, average p (X x))) *
          plus Λ (bond β a) (site η a) fun ω => Real.exp (t * excess a U h ω) := by
      rw [centered, plus, sample, ← average_mul]
      refine congrArg (average p) (funext fun b => ?_)
      rw [hexc, ← Real.exp_add, Finset.sum_sub_distrib]
      exact congrArg Real.exp (by ring)
    rw [hc, hc, mul_mul_mul_comm, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero,
      one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
