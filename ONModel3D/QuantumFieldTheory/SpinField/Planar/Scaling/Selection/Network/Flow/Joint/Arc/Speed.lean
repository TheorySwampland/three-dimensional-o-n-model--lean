module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Feedback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Motion

/-! The measured detector velocity determines the source in
both tables. The transition replaces the short column by the
long one and leaves the detector speed unchanged. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Change (array)
open Module
open scoped Matrix

section

variable {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (φ : R →+* S) (A : Letter.Period.Metric.Change ι R) (W L : Matrix ι ι R)
    (v : ι → S)

theorem undo (h : φ.mapMatrix ((A.val * W) * L) *ᵥ v = v) :
    φ.mapMatrix (A⁻¹).val *ᵥ v = φ.mapMatrix W *ᵥ (φ.mapMatrix L *ᵥ v) := by
  conv_lhs => arg 2; rw [← h]
  rw [← Letter.Period.Mark.action,← mul_assoc,← mul_assoc,A.inv_mul,one_mul,
    Letter.Period.Mark.action]

theorem transition_action {B C D : Matrix ι ι R} (hc : C * W = D)
    (h : φ.mapMatrix B *ᵥ v = φ.mapMatrix W *ᵥ (φ.mapMatrix L *ᵥ v)) :
    φ.mapMatrix (C*B) *ᵥ v = φ.mapMatrix D *ᵥ (φ.mapMatrix L *ᵥ v) := by
  rw [Letter.Period.Mark.action,h,← Letter.Period.Mark.action φ C,hc]

end

variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Basis ι ℝ E) {J : (ι → ℝ) ≃L[ℝ] E}
    {P : (ι → ℝ) → (ι → ℝ) →L[ℝ] E}
    (hp : AnalyticAt ℝ P 0) (hj : P 0 = J.toContinuousLinearMap)
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (W : Letter.Period.Metric.Change ι (Separated.Quotient Z M))
    {V L : Matrix ι ι (Separated.Quotient Z M)}
    {C : (ι → ℝ) → (ι → ℝ) →L[ℝ] ι → ℝ}
    {S : Type} [CommRing S] (φ : Separated.Quotient Z M →+* S)

set_option maxHeartbeats 1600000 in
theorem sources (hC : AnalyticAt ℝ C 0) (hc : array Z M C * W.val = V)
    (v : ι → S) (h : φ.mapMatrix ((detector e Z M hp hj * W).val * L) *ᵥ v = v) :
    let B := backward e J P
    φ.mapMatrix (array Z M B) *ᵥ v = φ.mapMatrix W.val *ᵥ (φ.mapMatrix L *ᵥ v) ∧
    φ.mapMatrix (array Z M (fun z => (C z).comp (B z))) *ᵥ v =
      φ.mapMatrix V *ᵥ (φ.mapMatrix L *ᵥ v) := by
  intro B
  have hu : φ.mapMatrix (array Z M B) *ᵥ v = φ.mapMatrix W.val *ᵥ (φ.mapMatrix L *ᵥ v) :=
    undo φ (detector e Z M hp hj) W.val L v h
  refine ⟨hu,?_⟩
  rw [compose Z M hC (backward_analytic e hp hj)]
  exact transition_action (R := Separated.Quotient Z M) (ι := ι) (S := S) φ W.val L v
    (C := array Z M C) (D := V) (B := array Z M B) hc hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
