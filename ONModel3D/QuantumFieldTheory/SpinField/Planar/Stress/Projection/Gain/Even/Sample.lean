module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Even.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-!
# Scalar readings on the angular half-box
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter MeasureTheory NonGaussian WallGate
open XY.Current (internalBonds mem_internal internal_mono)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology



variable {X : Observable} {Λ : Finset Site}

/-- Only central inversion and complex conjugation of the internal
angles are needed in the reflection comparison. -/
structure Signed (X : Observable) : Prop where
  half : ∀ ω, X (rotateConfig (XY.spinMul (-1)) ω) = X ω
  conjugate : ∀ ω, X (rotateConfig XY.spinConjugation ω) = X ω

theorem Signed.of_invariant (h : Invariant X) : Signed X :=
  ⟨fun ω => h _ ω _ (fun _ => rfl), fun ω => h _ ω _ (fun _ => rfl)⟩

theorem sample_rotate (hs : DependsOn X (Λ : Set Site))
    (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (h : ∀ ω, X (rotateConfig O ω) = X ω)
    (z w : ↥Λ → Circle)
    (he : ∀ i, XY.point (rotateSpin O (XY.point.symm (z i))) = w i) :
    sample Λ X w = sample Λ X z := by
  let σ := fillRegion Λ (exterior 0) ((XY.points ↥Λ).symm z)
  refine Eq.trans ?_ (h σ)
  apply hs
  intro x hx
  change fillRegion Λ (exterior 0) ((XY.points ↥Λ).symm w) x =
    rotateSpin O (fillRegion Λ (exterior 0) ((XY.points ↥Λ).symm z) x)
  rw [fillRegion, fillRegion, dite_eq_left (show x ∈ Λ from hx), dite_eq_left (show x ∈ Λ from hx)]
  apply XY.point.injective
  exact (XY.point.apply_symm_apply _).trans (he ⟨x, hx⟩).symm

theorem sample_neg (h : Signed X) (hs : DependsOn X (Λ : Set Site)) (z : ↥Λ → Circle) :
    sample Λ X (-z) = sample Λ X z := by
  apply sample_rotate hs (XY.spinMul (-1)) h.half
  intro i
  rw [XY.point_rotate, Homeomorph.apply_symm_apply, neg_one_mul]
  rfl

theorem sample_inv (h : Signed X) (hs : DependsOn X (Λ : Set Site)) (z : ↥Λ → Circle) :
    sample Λ X z⁻¹ = sample Λ X z := by
  apply sample_rotate hs XY.spinConjugation h.conjugate
  intro i
  rw [XY.point_conjugation, Homeomorph.apply_symm_apply]
  rfl

namespace Half

variable (D : Half)

/-- Free law in the entire doubled box. -/
def law := volumeLaw (N := 2) betaChi D.full 0 (exterior 0)

/-- A reflected local reading. -/
def turn (X : Observable) : Observable := fun σ => X (σ ∘ D.flip)

theorem continuous_turn (hX : Continuous X) : Continuous (D.turn X) :=
  hX.comp (continuous_pi fun i => continuous_apply (D.flip i))

theorem depends_turn (h : DependsOn X (D.left : Set Site)) :
    DependsOn (D.turn X) (D.full : Set Site) := by
  intro σ τ he
  exact h fun _ hi => he _ (D.flip_full hi)

theorem sample_left (h : DependsOn X (D.left : Set Site)) (z : Pair ↥D.left) :
    sample D.full X (D.join z) = sample D.left X z.1 := by
  apply h
  intro x hx
  rw [fillRegion, fillRegion, dite_eq_left (D.left_full hx), dite_eq_left (show x ∈ D.left from hx)]
  exact congrArg XY.point.symm (D.join_left z ⟨x, hx⟩)

theorem sample_right (h : DependsOn X (D.left : Set Site)) (z : Pair ↥D.left) :
    sample D.full (D.turn X) (D.join z) = sample D.left X z.2 := by
  apply h
  intro x hx
  rw [Function.comp_apply, fillRegion, fillRegion, dite_eq_left (D.flip_full hx),
    dite_eq_left (show x ∈ D.left from hx)]
  exact congrArg XY.point.symm (D.join_right z ⟨x, hx⟩)

theorem average_law (o : ↥D.full) (hX : Continuous X) (hs : DependsOn X (D.full : Set Site)) :
    (∫ σ, X σ ∂D.law.toMeasure) = Twist.average (siteWeight D.full) (sample D.full X) := by
  have h := average_induced betaChi o (Finset.Subset.refl D.full) hX hs
  rw [← Hole.kept_weight o (Finset.Subset.refl D.full), Hole.kept_full] at h
  exact h.symm

theorem integral_left (o : ↥D.full) (hX : Continuous X) (hs : DependsOn X (D.left : Set Site)) :
    let F := sample D.left X
    let W := siteWeight D.left
    let T := region D.left D.face
    (∫ σ, X σ ∂D.law.toMeasure) = coupled T betaChi (F*W) W / coupled T betaChi W W := by
  intro F W T
  rw [D.average_law o hX (by intro σ τ h; exact hs (fun _ hi => h _ (D.left_full hi))), Twist.average,
    D.partition, ← D.preserving.integral_comp']
  refine congrArg (· / coupled T betaChi W W) (integral_congr_ae (.of_forall fun z => ?_))
  dsimp only
  rw [D.sample_left hs, D.weight_join, Pi.mul_apply]
  unfold F W T
  ring

theorem integral_pair (o : ↥D.full) (hX : Continuous X) (hs : DependsOn X (D.left : Set Site)) :
    let F := sample D.left X
    let W := siteWeight D.left
    let T := region D.left D.face
    (∫ σ, X σ * D.turn X σ ∂D.law.toMeasure) =
      coupled T betaChi (F*W) (F*W) / coupled T betaChi W W := by
  intro F W T
  have hh : DependsOn (X * D.turn X) (D.full : Set Site) := by
    intro σ τ h
    rw [Pi.mul_apply, Pi.mul_apply, hs (fun _ hi => h _ (D.left_full hi)), D.depends_turn hs h]
  change (∫ σ, (X * D.turn X) σ ∂D.law.toMeasure) = _
  rw [D.average_law o (hX.mul (D.continuous_turn hX)) hh, Twist.average,
    D.partition, ← D.preserving.integral_comp']
  refine congrArg (· / coupled T betaChi W W) (integral_congr_ae (.of_forall fun z => ?_))
  change sample D.full X (D.join z) * sample D.full (D.turn X) (D.join z) *
      siteWeight D.full (D.join z) = _
  rw [D.sample_left hs, D.sample_right hs, D.weight_join]
  simp only [Pi.mul_apply]
  unfold F W T
  ring

end Half

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Even
end
