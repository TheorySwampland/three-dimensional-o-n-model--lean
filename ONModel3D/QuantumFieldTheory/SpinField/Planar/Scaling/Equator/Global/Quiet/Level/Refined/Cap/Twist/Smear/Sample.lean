module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Standard

/-! Apply both shifted tests at the same dyadic level. The level is
independent of the argument of the Gaussian test and of modular time. -/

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

theorem sampled (q : Reading (M (disc 1)) Ω J l p)
    (hΩ : ‖Ω‖ = 1) (hd : 0 ≤ d) (hB : 0 ≤ B) (hN : 16*(1+d) ≤ N)
    {X : ℕ → Row.self (M (disc 1))} {Y : ℕ → Row.self (M (disc 1)).commutant}
    (hp : ∀ j, Filtered.Collar.Pair (M := M) q (X j) (Y j) v
      (B*Cone.level j^d) (B*Cone.level j^(d-(N:ℝ))))
    (hn : 0 < n) (z : ℂ) :
    ∀ᶠ L : ℝ in atTop,
      ‖X (index d L)‖ ≤ exp (L^2/4) ∧ ‖Y (index d L)‖ ≤ exp (L^2/4) ∧
      ‖cut (standard q.disk.1 q.disk.2) n z L v -
        cut (standard q.disk.1 q.disk.2) n (z+height) L ((X (index d L)).val Ω)‖ ≤
          exp (-(L^2)/8) ∧
      ‖cut (standard q.disk.1 q.disk.2) n z L v -
        cut (standard q.disk.1 q.disk.2) n (z-height) L ((Y (index d L)).val Ω)‖ ≤
          exp (-(L^2)/8) := by
  filter_upwards [operator q.disk.1 q.disk.2 hΩ hn z v,cost hd hB hN] with L he hc
  have ha := hp (index d L)
  have hx := ha.boundX.trans hc.1
  have hy := ha.boundY.trans hc.1
  exact ⟨hx,hy,he _ _ hx hy (ha.errorX.trans hc.2) (ha.errorY.trans hc.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
