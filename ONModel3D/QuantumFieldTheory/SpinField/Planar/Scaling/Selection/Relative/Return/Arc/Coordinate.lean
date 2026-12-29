module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Separated.Quotient

/-! Real coordinates of the coefficients of a stationary jet separate
points in the common arc quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated

open MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet realForm)

def jetBasis (n : ℕ) : Module.Basis (Fin (n+1)) ℂ (Jet ℂ n) :=
  (AdjoinRoot.powerBasisAux' (Polynomial.monic_X_pow (R := ℂ) (n+1))).reindex
    (finCongr (by simp))

/-- The real or imaginary part of coefficient k. -/
def jetCoordinate (n : ℕ) (k : Fin (n+1)) (imaginary : Bool) : RealJet n →ₗ[ℝ] ℝ :=
  (if imaginary then Complex.imLm else Complex.reLm).comp
    ((((jetBasis n).coord k).restrictScalars ℝ).comp (realForm n).val.toLinearMap)

theorem jetCoordinate_ext {n : ℕ} {x y : RealJet n}
    (h : ∀ k b, jetCoordinate n k b x = jetCoordinate n k b y) : x = y := by
  apply Subtype.ext
  apply (jetBasis n).repr.injective
  ext k
  apply Complex.ext
  · exact h k false
  · exact h k true

variable {ι : Type} (F : ι → MvPowerSeries ι ℝ) (M : ℕ)

/-- A stationary arc and a real coefficient coordinate of its target. -/
structure Coordinate where
  order : Fin (M+1)
  arc : QuotientRing ι F M →ₐ[ℝ] RealJet order.val
  index : Fin (order.val+1)
  imaginary : Bool

variable {F M}

def Coordinate.read (c : Coordinate F M) : Quotient F M →ₗ[ℝ] ℝ :=
  (jetCoordinate c.order c.index c.imaginary).comp
    (evaluate (Nat.le_of_lt_succ c.order.isLt) c.arc).toLinearMap

theorem coordinate_ext {x y : Quotient F M}
    (h : ∀ c : Coordinate F M, c.read x = c.read y) : x = y := by
  apply ext
  intro n hn ψ
  apply jetCoordinate_ext
  intro k b
  exact h ⟨⟨n,Nat.lt_succ_of_le hn⟩,ψ,k,b⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Separated
end
