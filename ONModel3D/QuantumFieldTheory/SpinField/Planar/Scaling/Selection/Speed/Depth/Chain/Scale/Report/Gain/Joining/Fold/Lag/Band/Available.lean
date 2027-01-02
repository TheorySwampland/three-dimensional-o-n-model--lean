module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Lead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The boundedness argument needs one rough estimate for a fixed first time and a subexponential estimate for the short initial range. Only the remaining rows use the two terminal measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset Network Critical
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}
    {K j k h i n : ℕ} {a δ P C : ℝ}
open TreeJet (late later_iff late_high)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {T : ℕ → ℕ}
    {Y : ℕ → X → X → Field κ} {M ε : ℝ}
variable {ρ γ σ c q : ℝ} {p : Field κ}

def Available (l : Filter ℕ) (T : ℕ → ℕ) (Y : ℕ → X → X → Field κ)
    (F : Flow.Frame κ) (K k : ℕ) (a ρ γ σ ε : ℝ) : Prop :=
  ∀ᶠ z in late l T, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
    ∀ i, F.period*(z.2:ℝ)^K ≤ (Axis.scale F i z.2).val →
    ∀ n, Cut F K z.2 i n → Trial F (Y z.1 x y) z.2 i n k a ρ γ σ ε

def Started (l : Filter ℕ) (T : ℕ → ℕ) (Y : ℕ → X → X → Field κ)
    (F : Flow.Frame κ) (K k : ℕ) : Prop :=
  Initial l T Y F K k ∧ ∀ ε > (0:ℝ), ∀ᶠ z in late l T,
    ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
    ∀ i, Live F K z.2 i → (Axis.scale F i z.2).val < F.period*(z.2:ℝ)^K →
    ∀ c h, h ≤ k → |Y z.1 x y z.2 i c h| ≤ exp (ε*z.2)

theorem Available.holding (h : Available l T Y F K k a ρ γ σ ε)
    (hs : Started l T Y F K k) (ha : 0 < a) :
    Holding l T Y F K k a := by
  refine hold ha hs.1 ?_
  filter_upwards [h,hs.2 (a/2) (half_pos ha),late_high.eventually (eventually_ge_atTop 2),
    late_high.eventually (factor (half_lt_self ha) (slack_pos ha) 1)]
    with z ht hu hj hh x hx y hy
  rw [one_mul] at hh
  exact stage ha hj
    (fun i hi hv c h' hk => (hu x hx y hy i hi hv c h' hk).trans hh)
    (fun i hv n hn => (ht x hx y hy i hv n hn).dropped hn ha)

omit [Fintype κ] in
theorem available_range (F : Flow.Frame κ) (K : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ i : ℕ, 4*i ≤ j →
      F.period*(j:ℝ)^K ≤ (Axis.scale F i j).val := by
  have ht : F.period ≤ F.ratio.val := le_self_pow₀ F.period_gt.le F.long_pos
  filter_upwards [wide F K] with j hj i hi
  exact (mul_le_mul_of_nonneg_right ht (by positivity)).trans (hj i (by omega)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
