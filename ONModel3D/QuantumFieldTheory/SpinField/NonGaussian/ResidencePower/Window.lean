module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Moment
import Mathlib.Tactic.Positivity

/-! On two separated windows, small visits force a large
quadratic moment. Interpolation with only a cubic bound recovers
the lower estimate in `embedding/association/residence-power.md` (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (evaluation freeState)
open Bridge Bridge.Arm Dipole
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

variable {E F S : Finset Site} {M N a c t : ℝ} {b : ℕ → Site}

/-- Extract a common finite volume and sink from two successive
eventual statements. No uniformity in the sink is required. -/
theorem exists_box {p : ℕ × ℕ → Prop} (h : ∀ᶠ i in boxes, p i) : ∃ i, p i := by
  obtain ⟨n,hn⟩ := (eventually_curry_iff.mp h).exists
  obtain ⟨r,hr⟩ := hn.exists
  exact ⟨(n,r),hr⟩

/-- A time law suffices at the third moment. The parameter `t`
will be the square root of the axial charge-two kernel. -/
def Cubic (μ : ProbabilityMeasure (SpinConfiguration 2)) (z : Site)
    (E F S : Finset Site) (B : ℝ) : Prop :=
  ∃ (Ω : Type) (W : (Ω → ℝ) →ₗ[ℝ] ℝ) (w : Site → Ω → ℝ),
    Time μ z E F S W w ∧ W ((∑ x ∈ S, w x)^3) ≤ B

/-- The two branches require only a constant depending on the lower kernel
bound `c` and the third-moment constant `M`. -/
def cost (c M : ℝ) : ℝ := max (Real.sqrt (8/c)) (8*M/(c/2)^2)

theorem cost_pos (hc : 0 < c) (hm : 0 < M) : 0 < cost c M :=
  lt_of_lt_of_le (by positivity : 0 < 8*M/(c/2)^2) (le_max_right _ _)

theorem reverse_window (hb : Remote ν b) (hν : IsFreeBoundaryState betaChi ν)
    (hp : IsVisit betaChi P) (hE : E ⊆ S) (hF : F ⊆ S)
    (hn : 0 < N) (ht : 0 < t) (ha : 0 ≤ a) (hc : 0 < c) (hm : 0 < M)
    (he : N ≤ E.card) (hf : N ≤ F.card) (hs : S.card ≤ 2 * N)
    (hv : ∀ x ∈ S, P x ≤ a)
    (hd : ∀ x ∈ E, ∀ y ∈ F, P (x-y) ≤ a ∧ P (y-x) ≤ a)
    (hG : ∀ x ∈ E, ∀ y ∈ F, 8 * twoPoint ν (y-x) ≤ twoPoint ν x)
    (hk : ∀ x ∈ E, ∀ y ∈ F, c * t^2 ≤ Charge.kernel ν (y-x))
    (h₃ : ∀ᶠ p in boxes, Cubic (law p) (b p.1) E F S (M * (N*t)^3)) :
    t ≤ cost c M * a := by
  rcases le_or_gt (c*t^2) (8*a^2) with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    exact h
  have hw := hb.eventually_window hν hp hE hv hd hG (fun x hx y hy => h.trans_le (hk x hx y hy))
  obtain ⟨p, ⟨h₁,h₂⟩, Ω, W, w, ht', h₃'⟩ := exists_box (hw.and h₃)
  refine le_trans (ht'.lower hE hF hn ht ha (half_pos hc) hm he hf hs h₁ ?_ h₃')
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ha)
  intro x hx y hy
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right (hk x hx y hy) zero_le_two).trans
    (h₂ x hx y hy).le) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
