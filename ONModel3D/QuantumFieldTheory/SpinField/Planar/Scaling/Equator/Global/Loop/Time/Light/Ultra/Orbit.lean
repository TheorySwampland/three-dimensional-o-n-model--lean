module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Compact

/-! # Separated products before and after the heat projection -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set Complex
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

def amplitudes (ξ Ω : sections E) (X Y : operators E) (i : ι) : ℂ → ℂ :=
  Arc.orbit (D.T i) (ξ.val i) (Ω.val i) (X.val i) (Y.val i)

def physical (ξ Ω : sections E) (X Y : operators E) (z : ℂ) : ℂ :=
  ⟪vector U ξ,operator U Y (D.evolution U z
    ((D.regular U).starProjection (operator U X (vector U Ω))))⟫_ℂ

theorem amplitudes_bound (ξ Ω : sections E) (X Y : operators E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in U, ∀ z : ℂ, 0 ≤ z.im → ‖D.amplitudes ξ Ω X Y i z‖ ≤ C := by
  obtain ⟨A,hA⟩ := X.property
  obtain ⟨B,hB⟩ := Y.property
  obtain ⟨c,hc⟩ := Ω.property
  obtain ⟨d,hd⟩ := ξ.property
  refine ⟨|d*(B*(A*c))|,abs_nonneg _,.of_forall fun i z hz => ?_⟩
  exact (Arc.orbit_bound (hd i) (hc i) (hA i) (hB i)
    (D.bound i z hz)).trans (le_abs_self _)

theorem amplitudes_limit (ξ Ω : sections E) (X Y : operators E) {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun i => D.amplitudes ξ Ω X Y i z) U (𝓝 (D.physical U ξ Ω X Y z)) := by
  rw [physical,D.evolution_project U hz,operator_vector,D.evolution_vector]
  refine (matrix_element U Y ξ (act (D.time z) (act X Ω))).congr ?_
  intro i
  rw [act_apply,D.time_apply hz.le,act_apply]
  rfl

theorem amplitudes_zero (ξ Ω : sections E) (X Y : operators E) :
    Tendsto (fun i => D.amplitudes ξ Ω X Y i 0) U
      (𝓝 ⟪vector U ξ,operator U Y (operator U X (vector U Ω))⟫_ℂ) := by
  rw [operator_vector]
  refine (matrix_element U Y ξ (act X Ω)).congr ?_
  intro i
  rw [amplitudes,Arc.orbit_zero (D.unit i)]
  rfl

theorem interior (hs : D.regular U ≤ D.stable U)
    (ξ Ω : sections E) (X Y : operators E) :
    Arc.Interior U (D.amplitudes ξ Ω X Y) (D.physical U ξ Ω X Y) := by
  have he : ∀ i, Differentiable ℂ (D.amplitudes ξ Ω X Y i) :=
    fun i => Arc.orbit_entire (D.entire i) _ _ _ _
  have hb := D.amplitudes_bound U ξ Ω X Y
  refine ⟨he,?_,hb,?_⟩
  · let v := (D.regular U).starProjection (operator U X (vector U Ω))
    have hm : v ∈ D.regular U := ((D.regular U).orthogonalProjectionOnto
      (operator U X (vector U Ω))).property
    have hh : ContinuousOn (fun z => D.evolution U z v) {z : ℂ | 0 ≤ z.im} := hs hm
    exact ((innerSL ℂ (vector U ξ)).continuous.comp
      (operator U Y).continuous).comp_continuousOn hh
  obtain ⟨_,hc,hb'⟩ := hb
  exact Arc.uniform_of_bounded he hc hb' fun _ => D.amplitudes_limit U ξ Ω X Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
