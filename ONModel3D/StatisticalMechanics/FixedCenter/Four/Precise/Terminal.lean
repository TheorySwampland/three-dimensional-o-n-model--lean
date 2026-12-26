module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Average

/-! The terminal record here is the one at the end of the specified round.
Every pre-decision gain in this or an earlier round can be charged to this record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise

open MeasureTheory LeeYang Moderate Scan Information
open Moderate.Variance (Tame)

variable {N : ℕ+} {a b : Fin N} {T κ : Type} [Fintype T] [DecidableEq T] [Fintype κ]
  {R : ℕ} {H : Config T N → ℝ} (hab : a ≠ b) (hH : Continuous H)
  (P : Plan T R) (j : Fin R) (D : Channel (T → Spin N) κ)

def terminal (ω : Tape T R) (σ : Config T N) : Expectation (T → Spin N) :=
  posterior hab hH (finish hab H P ω j) σ

def info : ℝ := scaled H P (fun ω σ => D.entropy (terminal hab hH P j ω σ))

def risk (w : Table T R N) (f : T → (T → Spin N) → ℝ) : ℝ :=
  avg H P fun x ω σ => w x ω σ * D.gain (terminal hab hH P j ω σ) (f x)

def full (f : T → (T → Spin N) → ℝ) : ℝ :=
  avg H P fun x ω σ => D.gain (terminal hab hH P j ω σ) (f x)

theorem terminal_tame {F : (T → Spin N) → ℝ} (hF : Continuous F) (ω : Tape T R) :
    Tame fun σ => terminal hab hH P j ω σ F :=
  posterior_tame hab hH (levels_finish hab H P ω j hH) hF

theorem terminal_gain_tame {F : (T → Spin N) → ℝ} (hF : Continuous F) (ω : Tape T R) :
    Tame fun σ => D.gain (terminal hab hH P j ω σ) F :=
  gain_tame hab hH D (levels_finish hab H P ω j hH) hF

theorem terminal_entropy_tame (ω : Tape T R) :
    Tame fun σ => D.entropy (terminal hab hH P j ω σ) :=
  entropy_tame hab hH D (levels_finish hab H P ω j hH)

theorem terminal_mean {F : (T → Spin N) → ℝ} (hF : Continuous F) (ω : Tape T R) :
    mean H (fun σ => terminal hab hH P j ω σ F) = mean H (fun σ => F (Record.lower σ)) :=
  Record.mean_adapted hab hH (hF.comp Record.continuous_lower)
    (adapted_finish hab H P ω j) (levels_finish hab H P ω j hH)

theorem full_eq {f : T → (T → Spin N) → ℝ} (hf : ∀ x, Continuous (f x)) :
    scaled H P (fun ω σ => ∑ x, D.gain (terminal hab hH P j ω σ) (f x)) =
      full hab hH P j D f :=
  scaled_sites P hH fun x => terminal_gain_tame hab hH P j D (hf x)

theorem risk_one (f : T → (T → Spin N) → ℝ) :
    risk hab hH P j D (fun _ _ _ => 1) f = full hab hH P j D f := by
  simp only [risk, full, one_mul]

theorem pre_risk (hp : Coins P) {r : Fin R} (hr : r ≤ j) {w : Table T R N}
    (hw : Weight hab H P r w) {f : T → (T → Spin N) → ℝ} (hf : ∀ x, Continuous (f x)) :
    avg H P (fun x ω σ => w x ω σ *
      D.gain (posterior hab hH (pre hab H P ω (P.atSite r x)) σ) (f x)) ≤
      risk hab hH P j D w f := by
  refine hp.avg_compare fun x ω => ?_
  exact gain_mono hab hH D (hf x) (adapted_pre hab H P ω (P.atSite r x))
    (levels_pre hab H P ω (P.atSite r x) hH) (adapted_finish hab H P ω j)
    (levels_finish hab H P ω j hH)
    (fun σ => (pre_subset_post hab H P ω _ σ).trans
      (post_subset_finish hab H P ω _ j σ hr))
    (weight_bounded hab P r x ω hw) (hw.nonneg x ω) (hw.known x ω)

theorem one_weight : Weight hab H P j (fun _ _ _ => 1) where
  measurable _ _ := measurable_const
  nonneg _ _ _ := zero_le_one
  le_one _ _ _ := le_rfl
  known _ _ _ _ _ := rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise
end
