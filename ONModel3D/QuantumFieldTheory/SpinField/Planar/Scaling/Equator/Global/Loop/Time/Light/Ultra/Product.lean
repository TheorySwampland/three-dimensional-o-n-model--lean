module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Arc.Mixed

/-! # Equal-time products on the full heat-generated space

The commutator controls the difference of the two boundary values on
a real interval. The first two angular moments identify the unprojected
equal-time product with both products of single compressions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow

open Filter Set Complex
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
  (D : Flow E) (U : Ultrafilter ι)

variable {X Y : operators E}

theorem track (h : D.Local U X Y) (t : ℝ) (ht : 0 < t) (x : sections E)
    (r : ℝ) (hr : 0 < r) (y : sections E) :
    Arc.Track U (D.amplitudes (D.heat t x) (D.heat r y) Y X)
      (D.amplitudes (D.heat t x) (D.heat r y) X Y) := by
  obtain ⟨d,N,hd,_,hc⟩ := h t ht x r hr y
  obtain ⟨M,_,hm⟩ := D.shift t ht x
  obtain ⟨P,_,hp⟩ := D.shift r hr y
  obtain ⟨A,ha⟩ := Y.property
  obtain ⟨B,hb⟩ := X.property
  obtain ⟨F,hf⟩ := (D.heat t x).property
  obtain ⟨G,hg⟩ := (D.heat r y).property
  refine ⟨d,|N+M*(A*(B*G))+F*(B*(A*P))|,hd,abs_nonneg _,?_⟩
  filter_upwards [hc] with i hi s hs
  have he (v : E i) :
      ⟪(D.heat t x).val i,D.T i s v⟫_ℂ =
        ⟪D.T i (-(s:ℂ)) ((D.heat t x).val i),v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,
      D.adjoint,conj_ofReal]
  exact (Arc.orbit_mixed he (hm i s) (hp i s) (hf i) (hg i) (ha i) (hb i)
    (D.bound i s (by simp)) (D.bound i (-(s:ℂ)) (by simp)) (hi s hs)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))

theorem identify (h : D.Local U X Y) (t : ℝ) (ht : 0 < t) (x : sections E)
    (r : ℝ) (hr : 0 < r) (y : sections E) :
    let ξ := vector U (D.heat t x)
    let Ω := vector U (D.heat r y)
    let P := (D.regular U).starProjection
    ⟪ξ,operator U X (operator U Y Ω)⟫_ℂ =
        ⟪ξ,operator U X (P (operator U Y Ω))⟫_ℂ ∧
      ⟪ξ,operator U X (operator U Y Ω)⟫_ℂ =
        ⟪ξ,operator U Y (P (operator U X Ω))⟫_ℂ := by
  have hs := D.regular_stable U
  have h₁ := D.interior U hs (D.heat t x) (D.heat r y) Y X
  have h₂ := D.interior U hs (D.heat t x) (D.heat r y) X Y
  have he := h₁.identify h₂ (D.track U h t ht x r hr y)
    (D.amplitudes_zero U _ _ _ _)
  rw [physical,physical,D.evolution_zero] at he
  exact he

theorem multiply (h : D.Local U X Y) (v : D.regular U) :
    (D.regular U).orthogonalProjectionOnto (operator U X (operator U Y v.val)) =
      D.compress U X (D.compress U Y v) :=
  D.project_on_regular U (R := operator U X * operator U Y)
    (S := operator U X * (D.regular U).starProjection * operator U Y)
    (fun t ht x r hr y => (D.identify U h t ht x r hr y).1) v

theorem multiply_reverse (h : D.Local U X Y) (v : D.regular U) :
    (D.regular U).orthogonalProjectionOnto (operator U X (operator U Y v.val)) =
      D.compress U Y (D.compress U X v) :=
  D.project_on_regular U (R := operator U X * operator U Y)
    (S := operator U Y * (D.regular U).starProjection * operator U X)
    (fun t ht x r hr y => (D.identify U h t ht x r hr y).2) v

theorem commute (h : D.Local U X Y) : Commute (D.compress U X) (D.compress U Y) :=
  ContinuousLinearMap.ext fun v =>
    (D.multiply U h v).symm.trans (D.multiply_reverse U h v)

theorem compress_product (h : D.Local U X Y) {Z : operators E}
    (hz : ∀ᶠ i in U, Z.val i = X.val i * Y.val i) :
    D.compress U Z = D.compress U X * D.compress U Y := by
  apply ContinuousLinearMap.ext
  intro v
  rw [D.compress_apply,operator_mul U hz]
  exact D.multiply U h v

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra.Flow
end
