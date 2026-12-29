module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex

/-! Real magnetic vectors passing all local matrix element tests form
a closed real subspace. This permits approximation by products of the
small rectangle indicators without a bound on the expansion coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open MeasureTheory Critical
open UniqueCFT.Entropy.Kosaki (complexVector)
open Recovery.Plane (space project)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : FieldLaw 2} (J : space μ →ₗᵢ[ℂ] H) (A M : VonNeumannAlgebra H) (Ω : H)

abbrev magneticPoint (x : Lp ℝ 2 μ.toMeasure) := J (project μ (complexVector x))

omit [CompleteSpace H] in
private theorem point_add (x y : Lp ℝ 2 μ.toMeasure) :
    magneticPoint J (x + y) = magneticPoint J x + magneticPoint J y := by
  have h : complexVector (x+y) = complexVector x + complexVector y :=
    map_add (Complex.ofRealCLM.compLpL 2 μ.toMeasure) _ _
  simp only [magneticPoint,h,map_add]

omit [CompleteSpace H] in
private theorem point_real (x : Lp ℝ 2 μ.toMeasure) (r : ℝ) :
    magneticPoint J (r • x) = (r:ℂ) • magneticPoint J x := by
  have h : complexVector (r • x) = (r:ℂ) • complexVector x := by
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (r • x),Lp.coeFn_smul r x,
      Lp.coeFn_smul (r:ℂ) (complexVector x),Complex.ofRealCLM.coeFn_compLp x]
      with ξ h₁ h₂ h₃ h₄
    simp only [complexVector,h₁,h₂,h₃,h₄,Pi.smul_apply,Complex.ofRealCLM_apply,
      smul_eq_mul,Complex.ofReal_mul]
  simp only [magneticPoint,h,map_smul]

def magneticSpace : Submodule ℝ (Lp ℝ 2 μ.toMeasure) where
  carrier := {x | Balanced A M Ω (magneticPoint J x)}
  zero_mem' := by
    change Balanced A M Ω (magneticPoint J 0)
    have h : complexVector (0 : Lp ℝ 2 μ.toMeasure) = 0 :=
      map_zero (Complex.ofRealCLM.compLpL 2 μ.toMeasure)
    rw [magneticPoint,h,map_zero,map_zero]
    exact balanced_zero A M Ω
  add_mem' := by
    intro x y hx hy
    change Balanced A M Ω (magneticPoint J (x+y))
    rw [point_add]
    exact Balanced.add hx hy
  smul_mem' := by
    intro c x hx
    change Balanced A M Ω (magneticPoint J (c • x))
    rw [point_real]
    exact Balanced.real hx c

theorem magneticSpace_closed :
    IsClosed (magneticSpace J A M Ω : Set (Lp ℝ 2 μ.toMeasure)) := by
  have h : Continuous (magneticPoint J) :=
    J.continuous.comp ((project μ).continuous.comp
      (Complex.ofRealCLM.compLpL 2 μ.toMeasure).continuous)
  exact (balanced_closed A M Ω).preimage h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
