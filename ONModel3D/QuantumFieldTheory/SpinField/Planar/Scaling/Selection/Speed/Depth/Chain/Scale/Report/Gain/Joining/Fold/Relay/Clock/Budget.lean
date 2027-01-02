module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Clock.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Payment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Choose one uniform degree budget for the entire arm and both of its terminal readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

open Real (exp log)

variable {κ : Type} [Fintype κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q : ℝ}
    {a : Arm.Rate} {u : Setting ν b D A₀ C₀ q a}
    {L j n k : ℕ} {M B H c A E K R σ : ℝ}


def weight (u : Setting ν b D A₀ C₀ q a) :=
  max u.M (Fintype.card κ * (5*(u.M+2)))

def base (u : Setting ν b D A₀ C₀ q a) (A : ℝ) :=
  max (exp A) (3+Fintype.card κ*(weight u)^2)

theorem base_one (u : Setting ν b D A₀ C₀ q a) (A : ℝ) : 1 ≤ base u A :=
  le_trans (show 1 ≤ (3:ℝ)+Fintype.card κ*(weight u)^2 by
    have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card κ)) (sq_nonneg (weight u))
    linarith only [h]) (le_max_right ..)

structure Budget (u : Setting ν b D A₀ C₀ q a) (k L : ℕ) (A σ : ℝ) where
  M : ℝ
  c : ℝ
  target : 1 ≤ M
  positive : 0 < c
  price : A+σ-L*log a.r + overhead L 1 2 (1+u.L) ≤ M
  errors : ∀ j ≥ 1,
    Mark.Error κ k (L*j) (exp (-c*j)) u.H u.cap 0 1 (base u A) u.β u.M
      u.surcharge u.Z (exp (-M*j))

theorem prepare (u : Setting ν b D A₀ C₀ q a) (k L : ℕ) (A σ : ℝ) :
    Nonempty (Budget u k L A σ) := by
  let M := max 1 (A+σ-L*log a.r + overhead L 1 2 (1+u.L))
  obtain ⟨c,hc,he⟩ := error u L k (base_one u A) M
  exact ⟨M,c,le_max_left ..,hc,le_max_right ..,he⟩

namespace Budget

variable (t : Budget u k L A σ)

def fee (r : ℝ) (j : ℕ) (hj : 1 ≤ j) : Fee κ :=
  ⟨ν,b,D,A₀,C₀,q,a,u,k,L*j,r,exp (-t.c*j),exp (-t.M*j),weight u,base u A,
    (Real.exp_pos _).le,(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (zero_le_one.trans t.target))
        (Nat.cast_nonneg _)),base_one u A,le_max_left ..,le_max_right ..,le_max_right ..,
    t.errors j hj⟩

theorem initial (r : ℝ) (hj : 1 ≤ j) :
    exp (A*j) ≤ (t.fee r j hj).B^j := by
  rw [mul_comm,Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (le_max_left ..) _

end Budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Clock
end
