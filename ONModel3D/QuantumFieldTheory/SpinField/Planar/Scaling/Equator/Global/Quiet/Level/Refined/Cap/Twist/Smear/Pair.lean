module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Sample
import Mathlib.Tactic.Linarith

/-! The two displaced readings against any one testing vector have
a common scalar error. Its norm can grow exponentially in the time
interval and polynomially in the approximation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear

open Filter MeasureTheory Set
open Complex (I)
open Real (exp)
open scoped Topology Real ComplexConjugate

variable {n : ℕ} {z w : ℂ} {s t L : ℝ}
open UniqueCFT.Modular
open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : StandardSubspace H} {x y v : H}

open Refined.Quarter (along)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Thermal.Dose.Transport.Physical (disc)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Cone (level fee)

variable {M : Set ℂ → VonNeumannAlgebra H} {A : VonNeumannAlgebra H} {Ω : H}
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {d B : ℝ} {N : ℕ}

theorem pair (q : Reading (M (disc 1)) Ω J l p)
    (hΩ : ‖Ω‖ = 1) (hd : 0 ≤ d) (hB : 0 ≤ B) (hN : 16*(1+d) ≤ N)
    {X : ℕ → Row.self (M (disc 1))} {Y : ℕ → Row.self (M (disc 1)).commutant}
    (hp : ∀ j, Filtered.Collar.Pair (M := M) q (X j) (Y j) v
      (B*Cone.level j^d) (B*Cone.level j^(d-(N:ℝ))))
    (hn : 0 < n) (z : ℂ) :
    ∀ᶠ L : ℝ in atTop, ∀ a : H,
      ‖⟪cut (standard q.disk.1 q.disk.2) n (z+height) L ((X (index d L)).val Ω),a⟫_ℂ -
        ⟪cut (standard q.disk.1 q.disk.2) n (z-height) L ((Y (index d L)).val Ω),a⟫_ℂ‖ ≤
      (2*exp (-(L^2)/8))*‖a‖ := by
  filter_upwards [sampled q hΩ hd hB hN hp hn z] with L he a
  obtain ⟨_,_,hx,hy⟩ := he
  rw [← inner_sub_left]
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [two_mul]
  rw [norm_sub_rev] at hx
  exact (norm_sub_le_norm_sub_add_norm_sub _ (cut (standard q.disk.1 q.disk.2) n z L v) _).trans
    (add_le_add hx hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
