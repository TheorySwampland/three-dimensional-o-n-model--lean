module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Record.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Allow arbitrary additional terminal accuracy after the cutoff is fixed. Use one exponential price on all measured columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era

open Critical Filter Network MeasureTheory
open Network.Flow.Mark (Book)
open Relay.Clock (Fund Budget OnTime)
open Real (exp log)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {κ : Type} [Fintype κ] {b : Book κ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {D₀ A₀ C b₀ M σ G Z β H τ A₂ ψ «λ₀» : ℝ} {B j k l m d : ℕ}
    {a : Fund ν b D₀ A₀ C b₀ B} {t : Budget a.u k l M σ}

open Relay.Record (Permit accuracy request radiusCost ticket)

theorem strengthen {A₃ : ℝ} (h : Permit a m j σ H A₂) (hA : A₂ ≤ A₃) :
    Permit a m j σ H A₃ := by
  have hδ := (Layout.precision_pos a.u).le
  have hH := zero_le_one.trans a.u.tuning.weight
  refine ⟨h.growth,le_trans ?_ h.paid,h.small⟩
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply add_le_add le_rfl
  unfold Raw.allowance Compare.loss
  have hx := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hA) (Nat.cast_nonneg (α := ℝ) j))
  gcongr

structure Schedule (a : Fund ν b D₀ A₀ C b₀ B) (t : Budget a.u k l M σ)
    (m d j : ℕ) (G Z H A₂ : ℝ) : Prop where
  timely : OnTime a t G Z G j
  release : Permit a m j σ H A₂
  bounds : ∀ r : Spacing, r.val ≤ B*(j:ℝ)^d →
    Clock.start (ticket (a := a) t) σ j r ≤ exp (4*σ*j) ∧
      Clock.positive (ticket (a := a) t) σ j ≤ exp (4*σ*j)
  absorb : exp (-1*j) + exp (σ*j) ≤ exp (4*σ*j)

theorem scheduled (a : Fund ν b D₀ A₀ C b₀ B) (t : Budget a.u k l M σ)
    (m d : ℕ) (G Z : ℝ) (hσ : 0 < σ) (hM : σ < M)
    (hA : request a m σ H ≤ A₂) :
    ∀ᶠ j : ℕ in atTop, Schedule a t m d j G Z H A₂ := by
  filter_upwards [Clock.on_time (p := a) t (hσ.trans hM) hM G Z G,
    Record.permits a m σ H,Record.allowance (a := a) t hσ d,
    Lag.Band.factor (show σ < 4*σ by linarith) zero_lt_one 2] with j h₁ h₂ h₃ h₄
  refine ⟨h₁,strengthen h₂ hA,h₃,?_⟩
  have hx : exp (-1*j) ≤ exp (σ*j) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [hσ]) (Nat.cast_nonneg _))
  rw [two_mul,one_mul] at h₄
  exact (add_le_add hx le_rfl).trans h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era
end
