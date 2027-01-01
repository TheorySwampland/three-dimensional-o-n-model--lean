module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Work on the unscaled window for the second-aperture comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set Filter
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Moment.Trial (Resources Length)
open scoped Topology ContDiff

namespace Parameter

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control} {F : Frame} {w : Window}
    {m k j : ℕ} {x y c : Point 2} {J : Site → ℝ} {i : Fin 3}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → Point 2 → ℝ} {r : E}
    {f g Ω : Point 2 → ℝ} {B D K L M U V H R α β δ e p s t u v d a l ℓ ρ q₀ C η : ℝ}

variable {T : Design F.ν G} {X : Choice T m p C}
  {A N P Q t₀ d₀ : ℝ}

variable {τ : Rates} {σ μ : ℝ}


def ratioCost (m : ℕ) : ℝ := 16*(101+4*m)+2

def horizon (τ : Rates) (M : ℝ) := exp (16*(τ.b₄*M))

structure Motion (τ : Rates) (M B σ : ℝ) (m : ℕ) : Prop where
  time : 0 ≤ M
  positive : 0 < τ.b
  inner : 0 < τ.b₂
  field : 0 < τ.b_f
  narrow : 2*τ.b₂ ≤ τ.b
  outer : τ.b₂ ≤ τ.b₄
  width : τ.b_f ≤ τ.b₂
  large : 1 ≤ τ.C
  cone : 5 ≤ τ.b_f*M/100
  clearance : 64*τ.b₄ ≤ 1
  unit : 1 ≤ B
  scale : log B ≤ τ.b_f*M/100
  reserve : ratioCost m * τ.b₄ ≤ σ*τ.b/8
  gain : 0 < σ

namespace Motion

variable (h : Motion τ M B σ m)
include h

theorem spacing : 5 ≤ τ.b₄*M :=
  by linarith only [h.cone,mul_le_mul_of_nonneg_right (h.width.trans h.outer) h.time]

theorem small : τ.b_f*M/100 ≤ τ.b₄*M := by
  linarith only [h.cone,mul_le_mul_of_nonneg_right (h.width.trans h.outer) h.time]

theorem middle : aperture τ M B = Moment.middle τ M B := large_window τ M h.unit

theorem log_upper : log (aperture τ M B) ≤ -τ.b*M/2 := by
  rw [h.middle,Moment.middle,log_exp]
  linarith only [mul_le_mul_of_nonneg_right h.narrow h.time,h.scale,
    mul_le_mul_of_nonneg_right h.width h.time,mul_nonneg h.inner.le h.time]

theorem positive_aperture : 0 < aperture τ M B := by rw [h.middle]; exact exp_pos _

theorem comparison : aperture τ M B ∈ Icc (band τ M).v (band τ M).u := by
  refine ⟨le_max_left ..,?_⟩
  change aperture τ M B ≤ exp (-τ.b₂*M)
  exact (log_le_iff_le_exp h.positive_aperture).mp
    (h.log_upper.trans (by linarith only [mul_le_mul_of_nonneg_right h.narrow h.time]))

theorem cube : aperture τ M B ^ 3 ≤ Moment.small τ M 1 := by
  rw [Moment.small,log_one,zero_div,sub_zero,← log_le_iff_le_exp
    (pow_pos h.positive_aperture _),log_pow,Nat.cast_ofNat]
  linarith only [h.log_upper,mul_nonneg h.positive.le h.time]

theorem radius : 1 ≤ horizon τ M :=
  one_le_exp (by linarith only [h.spacing])

theorem room : log (horizon τ M) ≤ M/4 := by
  rw [horizon,log_exp]
  linarith only [mul_le_mul_of_nonneg_right h.clearance h.time]

theorem outer_limit : 4*(band τ M).L ≤ horizon τ M := by
  change 4*exp (τ.b₄*M) ≤ exp (16*(τ.b₄*M))
  have he : 4 ≤ exp (τ.b₄*M) := by linarith only [add_one_le_exp (τ.b₄*M),h.spacing]
  exact (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans
    (by rw [← exp_add,exp_le_exp]; linarith only [h.spacing])

theorem inner_limit : (horizon τ M)⁻¹ ≤ (band τ M).a := by
  change (horizon τ M)⁻¹ ≤ τ.C*exp (-τ.b₂*M)
  rw [horizon,← exp_neg]
  refine le_trans ?_ (le_mul_of_one_le_left (exp_pos _).le h.large)
  exact exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_right h.outer h.time,h.spacing])

end Motion
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
