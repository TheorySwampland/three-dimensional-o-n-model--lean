module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Smear.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Filter.Collar.Pair
public import UniqueCFT.Analysis.Modular.Complement

/-! For a real operator its vacuum vector is in the corresponding
standard subspace. This gives the displaced Gaussian estimates on
actual inner and outer operators with their original norm bounds. -/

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

theorem outer_quarter (u : Cyclic A Ω) (u' : Cyclic A.commutant Ω)
    (Y : Row.self A.commutant) :
    along (standard u u').symplComp (Y.val Ω) (π/2) = Row.opposite u u' Y := by
  have he : Cyclic A.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
  change _ = Quarter.test u' he Y.val (π/2)
  rw [Quarter.test,Y.property.2,standard_commutant u u' he]

theorem inner_quarter (u : Cyclic A Ω) (u' : Cyclic A.commutant Ω)
    (X : Row.self A) :
    along (standard u u') (X.val Ω) (π/2) = Row.quarter u u' X := by
  change _ = Quarter.test u u' X.val (π/2)
  rw [Quarter.test,X.property.2]

theorem operator (u : Cyclic A Ω) (u' : Cyclic A.commutant Ω) (hΩ : ‖Ω‖ = 1)
    (hn : 0 < n) (z : ℂ) (v : H) :
    ∀ᶠ L : ℝ in atTop, ∀ (X : Row.self A) (Y : Row.self A.commutant),
      ‖X‖ ≤ exp (L^2/4) → ‖Y‖ ≤ exp (L^2/4) →
      ‖Row.quarter u u' X-v‖ ≤ exp (-(L^2)) →
      ‖Row.opposite u u' Y-v‖ ≤ exp (-(L^2)) →
        ‖cut (standard u u') n z L v - cut (standard u u') n (z+height) L (X.val Ω)‖ ≤
          exp (-(L^2)/8) ∧
        ‖cut (standard u u') n z L v - cut (standard u u') n (z-height) L (Y.val Ω)‖ ≤
          exp (-(L^2)/8) := by
  have hb (Z : H →L[ℂ] H) : ‖Z Ω‖ ≤ ‖Z‖ := (Z.le_opNorm Ω).trans_eq (by rw [hΩ,mul_one])
  filter_upwards [result (standard u u') hn z v] with L h X Y h₁ h₂ h₃ h₄
  refine h (X.val Ω) (selfAdjoint_mem X.property.1 X.property.2 Ω) (Y.val Ω)
    (commutant_le A Ω (selfAdjoint_mem Y.property.1 Y.property.2 Ω))
    ((hb _).trans h₁) ((hb _).trans h₂) ?_ ?_
  · rwa [inner_quarter]
  rwa [outer_quarter u u']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Smear
end
