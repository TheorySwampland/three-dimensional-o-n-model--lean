module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator

/-! Uniform errors for finite local matrix elements pass to the Hilbert ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Filter
open Light (Index Patch)
open Light.Ultra Light.Wave

/-- The operator is a readout on the indicated patch of the finite layer. -/
def OnAt (P : Patch) (p : Index) (Z : Layer p →L[ℂ] Layer p) : Prop :=
  ∃ hp : P.bits p ⊆ Patch.total p, ∃ x : Matrix (P.space p) (P.space p) ℂ, Z = onRegion hp x

theorem assemble {P Q : Patch} {V : Ultrafilter Index} {Y : operators Layer} {L ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (h : ∀ᶠ p in V, ∃ Z : Layer p →L[ℂ] Layer p, OnAt Q p Z ∧ ‖Z‖ ≤ L ∧
      ∀ hp : P.bits p ⊆ Patch.total p, ∀ x,
        let X := onRegion hp x
        let u := Light.Wave.state.val p
        ‖inner ℂ (X u) (Z u) - inner ℂ (X u) (Y.val p u)‖ ≤ ε*‖X‖) :
    ∃ Z : operators Layer, On V Q Z ∧ ‖operator V Z‖ ≤ L ∧
      ∀ X : operators Layer, On V P X → ∀ C : ℝ, (∀ p, ‖X.val p‖ ≤ C) →
        ‖inner ℂ (operator V X (vector V Light.Wave.state)) (operator V Z (vector V Light.Wave.state)) -
          inner ℂ (operator V X (vector V Light.Wave.state)) (operator V Y (vector V Light.Wave.state))‖ ≤ ε*C := by
  classical
  let Good (p : Index) (Z : Layer p →L[ℂ] Layer p) : Prop := OnAt Q p Z ∧ ‖Z‖ ≤ L ∧
    ∀ hp : P.bits p ⊆ Patch.total p, ∀ x,
      let X := onRegion hp x
      let u := Light.Wave.state.val p
      ‖inner ℂ (X u) (Z u) - inner ℂ (X u) (Y.val p u)‖ ≤ ε*‖X‖
  change ∀ᶠ p in V, ∃ Z, Good p Z at h
  let z (p : Index) : Layer p →L[ℂ] Layer p := if hp : ∃ Z, Good p Z then hp.choose else 0
  have hz (p : Index) : ‖z p‖ ≤ L := by
    by_cases hp : ∃ Z, Good p Z
    · simpa only [z,dite_eq_left hp] using hp.choose_spec.2.1
    · simpa only [z,dite_eq_right hp,norm_zero] using hL
  have hg : ∀ᶠ p in V, Good p (z p) := by
    filter_upwards [h] with p hp
    simpa only [z,dite_eq_left hp] using hp.choose_spec
  let Z : operators Layer := ⟨z,L,hz⟩
  refine ⟨Z,hg.mono (fun _ hp => hp.1),norm_operator V hL (.of_forall hz),?_⟩
  intro X hX C hC
  rw [operator_vector,operator_vector,operator_vector]
  apply le_of_tendsto (((inner_vector V (act X Light.Wave.state) (act Z Light.Wave.state)).sub
    (inner_vector V (act X Light.Wave.state) (act Y Light.Wave.state))).norm)
  filter_upwards [hg,hX] with p hp hx
  obtain ⟨hfit,x,he⟩ := hx
  change ‖inner ℂ (X.val p (Light.Wave.state.val p)) (z p (Light.Wave.state.val p)) -
      inner ℂ (X.val p (Light.Wave.state.val p)) (Y.val p (Light.Wave.state.val p))‖ ≤ ε*C
  rw [he]
  exact (hp.2.2 hfit x).trans (mul_le_mul_of_nonneg_left (he ▸ hC p) hε)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
