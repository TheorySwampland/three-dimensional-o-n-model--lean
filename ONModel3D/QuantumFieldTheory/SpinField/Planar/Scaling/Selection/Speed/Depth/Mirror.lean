module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Shift
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Fourth-power scaling of the same mirror reading at two radii
gives a fixed-lag lower bound for the unnormalized signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Mirror

open Asymptotics Critical Filter MeasureTheory NonGaussian Real Stress.Fixed
open Equator.Peak.Wall (Table Template terminal error_fraction)
open Selection.Observation.Estimate.Discrete (Raw signal)
open scoped Topology

variable {b : ℝ → ℝ}

/-- Both physical radii use the vector selected at the original time. -/
def Fourth (μ : ProbabilityMeasure (SpinConfiguration 2)) (T : Template b)
    (s : ℕ → ℝ) (q : ℝ) : Prop :=
  (fun i => Shell.mirror μ (T.X (s i)) (terminal (s i+(q+log 16))) -
    exp (-(4*(q+log 16))) * Shell.mirror μ (T.X (s i)) (terminal (s i))) =o[atTop] (b ∘ s)

/-- A fixed fraction of the predicted fourth-power reading suffices. -/
def Lower (μ : ProbabilityMeasure (SpinConfiguration 2)) (T : Template b)
    (s : ℕ → ℝ) (q : ℝ) (i : ℕ) : Prop :=
  (1/2) * exp (-(4*(q+log 16))) * Shell.mirror μ (T.X (s i)) (terminal (s i)) ≤
    Shell.mirror μ (T.X (s i)) (terminal (s i+(q+log 16)))

variable {V : ℝ → Raw} {T : Template (signal V)} {α κ ξ t₀ K γ : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}

private theorem lag_of_lower (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hc : Current.BoundedTwist)
    (hγ : 0 < γ) (hγξ : γ < ξ) :
    ∃ c > (0:ℝ), ∀ η, 0 < η → η ≤ 1 → ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      (∀ i, exponential (signal V) t₀ η (s i) ≤ 2 * signal V (s i)) →
      (∀ i, error γ (s i) ≤ signal V (s i)) →
      ∀ q : ℝ, ∀ᶠ i in atTop, Lower μ T s q i → c * signal V (s i) ≤ signal V (s i+q) := by
  obtain ⟨A,hA,hpeak⟩ := h.peak_unit hμ hc hγ hγξ
  obtain ⟨C,hC,hshift⟩ := h.shift hμ hc
  obtain ⟨ζ,hγζ,hζξ⟩ := exists_between hγξ
  let d := exp (-(4 * log 16))
  let c := A*d / (4*C)
  have hpos : 0 < c := by unfold c d; positivity
  have hcost : A*d/2 = C*c + C*c := by
    dsimp only [c]
    field_simp
    ring
  refine ⟨c,hpos,?_⟩
  intro η hη hη' s hs hp he q
  have hphase : exp (-(4*(q+log 16))) = exp (-(4*q))*d := by
    dsimp only [d]
    rw [← exp_add]
    congr 1
    ring
  have hf := error_fraction hs hγ he hγζ
  filter_upwards [hs.eventually hpeak, hs.eventually (hshift |q| ζ (hγ.trans hγζ) hζξ),
    hf.eventually_le_const hpos] with i hu hv hf' hl
  have hi := (error_pos γ (s i)).trans_le (he i)
  have hunit := (le_div_iff₀ hi).mp (hu η hη hη' (hp i) (he i))
  have htest := hv (s i+q) (by rw [add_sub_cancel_left]) (s i+(q+log 16))
    (by rw [add_assoc])
  rw [add_sub_cancel_left,mul_comm C (exp (-(4*q))),mul_assoc] at htest
  have hfloor : exp (-(4*q)) * ((A*d/2) * signal V (s i)) ≤
      Shell.mirror μ (T.X (s i)) (terminal (s i+(q+log 16))) := by
    calc
      _ = ((1/2) * exp (-(4*(q+log 16)))) * (A * signal V (s i)) := by rw [hphase]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hunit (by positivity)
      _ ≤ _ := hl
  have hbound := le_of_mul_le_mul_left (hfloor.trans htest) (exp_pos (-(4*q)))
  rw [hcost,add_mul,mul_add] at hbound
  simp only [mul_assoc] at hbound
  apply le_of_mul_le_mul_left _ hC
  linarith only [hbound,mul_le_mul_of_nonneg_left ((div_le_iff₀ hi).mp hf') hC.le]

theorem lag (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hc : Current.BoundedTwist)
    (hγ : 0 < γ) (hγξ : γ < ξ) :
    ∃ c > (0:ℝ), ∀ η, 0 < η → η ≤ 1 → ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      (∀ i, exponential (signal V) t₀ η (s i) ≤ 2 * signal V (s i)) →
      (∀ i, error γ (s i) ≤ signal V (s i)) →
      ∀ q : ℝ, Fourth μ T s q →
        ∀ᶠ i in atTop, c * signal V (s i) ≤ signal V (s i+q) := by
  obtain ⟨c,hc',hlag⟩ := lag_of_lower h hμ hc hγ hγξ
  obtain ⟨A,hA,hpeak⟩ := h.peak_unit hμ hc hγ hγξ
  refine ⟨c,hc',?_⟩
  intro η hη hη' s hs hp he q hf
  let d := exp (-(4*(q+log 16)))
  have hclose := (show _ =o[atTop] (signal V ∘ s) from hf).def
    (show 0 < (1/2) * d * A by positivity)
  filter_upwards [hlag η hη hη' s hs hp he q, hs.eventually hpeak, hclose]
    with i hstep hu hi
  have hpos := (error_pos γ (s i)).trans_le (he i)
  have hunit := (le_div_iff₀ hpos).mp (hu η hη hη' (hp i) (he i))
  apply hstep
  unfold Lower
  set M := Shell.mirror μ (T.X (s i)) (terminal (s i))
  set N := Shell.mirror μ (T.X (s i)) (terminal (s i+(q+log 16)))
  change (1/2) * d * M ≤ N
  change ‖N - d * M‖ ≤ ((1/2)*d*A) * ‖signal V (s i)‖ at hi
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos.le] at hi
  have hleft := (abs_le.mp hi).1
  have hright := mul_le_mul_of_nonneg_left hunit (show 0 ≤ (1/2)*d by positivity)
  rw [← mul_assoc] at hright
  have hsum : d * M = (1/2)*d*M + (1/2)*d*M := by ring
  linarith only [hleft,hright,hsum]

theorem lag_frequently (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hc : Current.BoundedTwist)
    (hγ : 0 < γ) (hγξ : γ < ξ) :
    ∃ c > (0:ℝ), ∀ η, 0 < η → η ≤ 1 → ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      (∀ i, exponential (signal V) t₀ η (s i) ≤ 2 * signal V (s i)) →
      (∀ i, error γ (s i) ≤ signal V (s i)) →
      ∀ q : ℝ, (∃ᶠ i in atTop, Lower μ T s q i) →
        ∃ᶠ i in atTop, c * signal V (s i) ≤ signal V (s i+q) := by
  obtain ⟨c,hc',hlag⟩ := lag_of_lower h hμ hc hγ hγξ
  refine ⟨c,hc',?_⟩
  intro η hη hη' s hs hp he q hl
  exact (hl.and_eventually (hlag η hη hη' s hs hp he q)).mono fun _ hi => hi.2 hi.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Mirror
end
