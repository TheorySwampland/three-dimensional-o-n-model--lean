module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Unitary
import Mathlib.Tactic.Linarith

/-! A contractive lift of a unitary agrees strongly on the requested
vectors. Including their inverse images gives the adjoint at the same time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift

open Filter
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Recover
open scoped InnerProductSpace Topology
attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index} {P : Patch} {J : H →ₗᵢ[ℂ] Space V Wave.Layer}
    {M : VonNeumannAlgebra H} {A B : H →L[ℂ] H} {s : Finset H} {C D : ℝ}

/-- Simultaneous action on a finite family, with a specified
uniform bound on the layer operators. -/
def Fits (J : H →ₗᵢ[ℂ] Space V Wave.Layer) (P : Patch) (s : Finset H)
    (A : H →L[ℂ] H) (C : ℝ) : Prop :=
  ∃ X : operators Wave.Layer, Wave.On V P X ∧ (∀ p, ‖X.val p‖ ≤ C) ∧
    ∀ x ∈ s, operator V X (J x) = J (A x) ∧ star (operator V X) (J x) = J (star A x)

private theorem saturated {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {T : K →L[ℂ] K} (hT : ‖T‖ ≤ 1) (u v : K)
    (h₁ : ‖u‖ = ‖v‖) (h₂ : ⟪v,T u⟫_ℂ = ⟪v,v⟫_ℂ) : T u = v := by
  have ht := T.le_of_opNorm_le hT u
  rw [one_mul,h₁] at ht
  have hs := norm_sub_sq (𝕜 := ℂ) (T u) v
  rw [inner_re_symm,h₂,inner_self_eq_norm_sq] at hs
  apply sub_eq_zero.mp
  rw [← norm_eq_zero,← sq_eq_zero_iff]
  exact (show ‖T u-v‖^2 ≤ 0 by
    linarith only [hs,pow_le_pow_left₀ (norm_nonneg _) ht 2]).antisymm (sq_nonneg _)

private theorem unitary_norm (hu : A ∈ unitary (H →L[ℂ] H)) (x : H) : ‖A x‖ = ‖x‖ :=
  Unitary.norm_map (⟨A,hu⟩ : unitary (H →L[ℂ] H)) x

theorem Fits.of_unitary {U : Ultrafilter ℕ} (hV : (V : Filter Index) ≤ mesh U)
    (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p) (hl : Localized V J P M)
    (hA : A ∈ M) (hu : A ∈ unitary (H →L[ℂ] H)) (s : Finset H) :
    Fits J P s A 1 := by
  classical
  let t := s ∪ s.image (fun z => star A z)
  obtain ⟨X,hX,hb,he⟩ := Equator.Rigid.Special.Axis.Purity.Insert.unitary_lift hV hP hl hA hu t
  have hn : ‖operator V X‖ ≤ 1 := norm_operator V zero_le_one (.of_forall hb)
  have hf (y) (hy : y ∈ t) : operator V X (J y) = J (A y) := by
    refine saturated hn _ _ ?_ ?_
    · rw [J.norm_map,J.norm_map,unitary_norm hu]
    rw [← pullback_inner,he y hy,J.inner_map_map]
  refine ⟨X,hX,hb,fun x hx => ⟨hf x (Finset.mem_union_left _ hx),?_⟩⟩
  have ha : A (star A x) = x :=
    congrArg (fun T : H →L[ℂ] H => T x) (Unitary.mem_iff.mp hu).2
  have hz := hf _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun z => star A z) hx))
  rw [ha] at hz
  refine saturated ((norm_star _).trans_le hn) _ _ ?_ ?_
  · rw [J.norm_map,J.norm_map,← unitary_norm hu (star A x),ha]
  rw [ContinuousLinearMap.star_eq_adjoint (operator V X),ContinuousLinearMap.adjoint_inner_right,
    hz,J.inner_map_map,J.inner_map_map]
  rw [inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,← unitary_norm hu (star A x),ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift
end
