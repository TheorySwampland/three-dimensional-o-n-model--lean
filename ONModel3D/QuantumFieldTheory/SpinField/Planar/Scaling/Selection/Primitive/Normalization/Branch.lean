module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Base

/-! Finite normalization and splitting on one prime component.
The number of sheets is the module rank over the chosen base.
No trace identity or condition on intersections of ideals is needed
in the splitting statement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization

open MvPowerSeries Module Selection.Projection
open UniqueCFT.Rigidity.Approx (Conv)

variable {ι β : Type} (P : Ideal (Formal ι)) (u : Formal β →ₐ[ℂ] Formal ι)

def restriction : Formal β →+* (Formal ι ⧸ P) :=
  (Ideal.Quotient.mk P).comp u.toRingHom

def FiniteBase : Prop :=
  (∀ i, Conv (u (X i))) ∧ Function.Injective (restriction P u) ∧ (restriction P u).Finite

def degree : ℕ :=
  let _ := (restriction P u).toAlgebra
  finrank (Formal β) (Formal ι ⧸ P)

theorem exists_finite_base [Fintype ι] [P.IsPrime] :
    ∃ (β : Type) (_ : Fintype β) (u : Formal β →ₐ[ℂ] Formal ι), FiniteBase P u := by
  obtain ⟨β,b,v,_,hc,hi,hf⟩ := finite_base (Ideal.Quotient.mk P)
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective)
  exact ⟨β,b,v,hc,hi,hf⟩

variable [Fintype β]

/-- A complete collection of parameter sheets on one branch. Distinct
sheets must be distinct as maps on the quotient. -/
def Splits : Prop :=
  ∃ (γ κ : Type) (_ : Fintype γ) (_ : Fintype κ)
    (m : β → γ →₀ ℕ) (h0 : ∀ i, m i ≠ 0)
    (A : κ → (Formal ι ⧸ P) →ₐ[ℂ] Formal γ),
    Function.Injective (exponent m) ∧ Function.Injective A ∧
    Fintype.card κ = degree P u ∧
    (∀ k x, A k (restriction P u x) = monomialTarget m h0 x) ∧
    ∀ k i, Conv (A k (Ideal.Quotient.mk P (X i)))

variable {P u} [Fintype ι] [P.IsPrime]

theorem Splits.cover (h : Splits P u) (hf : FiniteBase P u) :
    ∃ (γ κ J : Type) (_ : Fintype γ) (_ : Fintype κ) (_ : Fintype J)
      (D : Cover ι β γ κ J), D.ideal = P ∧ Regular D := by
  obtain ⟨γ,κ,g,k,m,h0,A,hi,hd,hn,hc,hx⟩ := h
  have : IsDomain (Formal β) := NoZeroDivisors.to_isDomain _
  let _ := (restriction P u).toAlgebra
  have : IsTorsionFree (Formal β) (Formal ι ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf.2.1
  have : Module.Finite (Formal β) (Formal ι ⧸ P) := hf.2.2
  obtain ⟨J,j,D,hD,hr⟩ := full_cover (Ideal.Quotient.mkₐ ℂ P) u hf.1
    (fun _ => rfl) m h0 hi A hd hn hc hx
  refine ⟨γ,κ,J,g,k,j,D,hD.trans ?_,hr⟩
  exact Ideal.mk_ker

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Normalization
end
