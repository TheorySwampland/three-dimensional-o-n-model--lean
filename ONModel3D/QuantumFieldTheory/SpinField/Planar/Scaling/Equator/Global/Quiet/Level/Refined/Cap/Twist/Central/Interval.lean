module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Central.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Tangent.Agree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Result

/-! Finite mesh data on the two sides of a physical disk. Only the unweighted scalar readings require approximation on the modular interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central

open Filter Real UniqueCFT.Modular
open Refined.Blend (loss loss_pos Affine Polynomial)
open Cap.Local (response)
open Complex (I)
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω x z y : H} {F : H → ℝ} {A P k : ℝ} {m : ℕ}
    {Y W : H →L[ℂ] H}

open Thermal.Dose.Transport.Physical (disc)
open Boost.Collar (gap)
open Set

variable {N : Set ℂ → VonNeumannAlgebra H} {S : StandardSubspace H}
    {a : ℝ → ℂ} {D E L ε : ℝ} {X : Row.self (N (disc 1))}
    {Y₀ : Row.self (N (disc 1)).commutant}

def Interval (N : Set ℂ → VonNeumannAlgebra H) (Ω : H) (S : StandardSubspace H)
    (a : ℝ → ℂ) (X : Row.self (N (disc 1))) (Y : Row.self (N (disc 1)).commutant)
    (L P : ℝ) (m : ℕ) (ε : ℝ) : Prop :=
  ∃ (B C : VonNeumannAlgebra H) (F J : H → ℝ),
    N (disc (1-Boost.Collar.gap L)) ≤ B ∧ C ≤ N (disc (1+Boost.Collar.gap L)) ∧
    Cyclic B Ω ∧ Cyclic B.commutant Ω ∧ Cyclic C Ω ∧ Cyclic C.commutant Ω ∧
    Fast.Test B.commutant Ω F P m ∧ Fast.Test C Ω J P m ∧
    (∀ z, Tangent.Both B C z Ω → Echo.value F Ω z = Echo.value J Ω z) ∧
    (∀ t ∈ Icc (-L) L, ‖(response F Ω (unitary S (-t) (X.val Ω)) : ℂ) - a t‖ ≤ ε) ∧
    (∀ t ∈ Icc (-L) L, ‖(response J Ω (unitary S (-t) (Y.val Ω)) : ℂ) - a t‖ ≤ ε)

theorem increase {P' : ℝ} (hf : Fast.Test M Ω F P m) (h : P ≤ P') :
    Fast.Test M Ω F P' m := by
  refine ⟨hf.affine,fun s hs Y hy hn he => ?_,hf.stable⟩
  exact (hf.bound s hs Y hy hn he).trans
    (mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hs) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Central
end
