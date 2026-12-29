module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Compare

/-! # Locality tested between positive heat intervals

The time window and the error constant may depend on each pair of
test sections. The estimate is required on a common tail for the
entire window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set Complex
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

def heat (t : ℝ) (x : sections E) : sections E :=
  act (D.time (t*I)) x

theorem vector_heat (t : ℝ) (x : sections E) :
    vector U (D.heat t x) = D.evolution U (t*I) (vector U x) :=
  (D.evolution_vector U _ x).symm

def Local (X Y : operators E) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ x : sections E, ∀ r : ℝ, 0 < r → ∀ y : sections E,
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ᶠ i in U, ∀ s : ℝ, |s| ≤ d →
      ‖⟪(D.heat t x).val i,
        (X.val i * (D.T i s * Y.val i * D.T i (-(s:ℂ))) -
         (D.T i s * Y.val i * D.T i (-(s:ℂ))) * X.val i) ((D.heat r y).val i)⟫_ℂ‖ ≤ C*|s|

theorem project_on_regular {R S : Space U E →L[ℂ] Space U E}
    (h : ∀ t : ℝ, 0 < t → ∀ x : sections E, ∀ r : ℝ, 0 < r → ∀ y : sections E,
      ⟪vector U (D.heat t x),R (vector U (D.heat r y))⟫_ℂ =
        ⟪vector U (D.heat t x),S (vector U (D.heat r y))⟫_ℂ)
    (v : D.regular U) :
    (D.regular U).orthogonalProjectionOnto (R v.val) =
      (D.regular U).orthogonalProjectionOnto (S v.val) := by
  let P := (D.regular U).orthogonalProjectionOnto
  have hs : D.regular U ≤ (P.comp R - P.comp S).ker := by
    apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker _)
    apply Submodule.span_le.mpr
    rintro _ ⟨r,hr,y,rfl⟩
    apply sub_eq_zero.mpr
    rw [← D.vector_heat]
    apply D.compare U
    intro t ht x
    rw [← D.vector_heat]
    exact h t ht x r hr y
  exact sub_eq_zero.mp (hs v.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
