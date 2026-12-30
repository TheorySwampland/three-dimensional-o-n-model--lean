module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Explicit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Time
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Member
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.State
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Reflection

/-! An entry at the height of the reflection plane is reproduced by the
reflection up to the parity of the component, so both members of its pair
are the same vector up to a sign. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization mirror_preserving)
open Equator.Loop.Time
open Slice
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open Selection.Letter.Packet.Field.Annulus (move)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Stress.Shear.Net (Space)
open scoped Topology ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {F : Point 2 → Fin 3 → Fin 3 → Space Q}

/-- The reflection about the height of a covariant tensor. -/
theorem flip_covariant (hF : Covariant Q F) (x : Point 2) (hx : x = Pi.single 0 (x 0)) (i j : Fin 3) :
    flip hν hS ha hl (x 0) (complexify Q (F x i j)) =
      ((timeSign i * timeSign j : ℝ) : ℂ) • complexify Q (F x i j) := by
  let b := x 0
  have hT := turn_preserving hν hS ha hl b
  have hθ : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure := mirror_preserving hν hS hl
  have hm := hF.moves (Pi.single 0 (2*b))
  let Y := F x i j
  have hr : Lp.compMeasurePreservingₗᵢ ℝ (turn b) hT Y = (timeSign i * timeSign j) • Y := by
    have h₁ : Lp.compMeasurePreservingₗᵢ ℝ (turn b) hT Y =
        Lp.compMeasurePreservingₗᵢ ℝ (move (Pi.single 0 (2*b))) hm
          (Lp.compMeasurePreservingₗᵢ ℝ zeroMirror hθ Y) := by
      apply Lp.ext
      refine (Lp.coeFn_compMeasurePreserving Y hT).trans ?_
      refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ hm).symm
      exact (hm.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving Y hθ)).symm
    have h₂ : Pi.single 0 (2*b) + timeFlip.mulVec x = x := by
      have h₃ : x 1 = 0 := by rw [hx]; simp
      have h₄ : x 2 = 0 := by rw [hx]; simp
      funext i
      rw [Pi.add_apply,timeFlip,Matrix.mulVec_diagonal]
      fin_cases i <;> simp [b,h₃,h₄]
      ring
    rw [h₁,hF.flip hθ x i j,map_smul,hF.move,h₂]
  have h₂ : Lp.compMeasurePreservingₗᵢ ℂ (turn b) hT (complexify Q Y) =
      ((timeSign i * timeSign j : ℝ) : ℂ) • complexify Q Y := by
    rw [complexify_mirror hT Y,hr,map_smul]
    exact (Complex.coe_smul _ _).symm
  apply Lp.ext
  change ⇑((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp (Lp.compMeasurePreservingₗᵢ ℂ (turn b) hT (complexify Q Y))) =ᵐ[_] _
  rw [h₂]
  filter_upwards [ContinuousLinearMap.coeFn_compLp (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    (((timeSign i * timeSign j : ℝ) : ℂ) • complexify Q Y),
    Lp.coeFn_smul ((timeSign i * timeSign j : ℝ) : ℂ) (complexify Q Y),complexify_ae Y] with w h₃ h₄ h₅
  rw [h₃,h₄,Pi.smul_apply,h₅]
  change conj (((timeSign i * timeSign j : ℝ) : ℂ) * (Y w : ℂ)) = _
  rw [map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
