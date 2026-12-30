module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! The Ward identity of the limit tensor. The strain of a divergence free
stream with compact support in the future integrates to zero. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization future project space)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Slice
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction.Response (mesh)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential velocity)
open Selection.Network.Eliminate.Origin.Cap.Traction (Moves strain_continuous)
open scoped Topology ComplexInnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ}

theorem stress_ward (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {α κ : ℝ} (hg : 4 ≤ (k:ℝ)) (hq : Parameters α κ) (hA : 1 < A)
    (hM : Moves hν W Y k α κ A) {P : Potential} (hP : ∀ i j, HasCompactSupport ⇑(P i j))
    (hPf : places P ⊆ future) :
    (∫ x, ∑ i, ∑ j, strain (velocity P) x i j •
      stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A x i j) = 0 := by
  let E := Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu)
  let J : space Q →ₗᵢ[ℂ] E := Recovery.Plane.Embedding.j r hν hS ha hl hn hu (nested_le U hV) ht he
  let T := stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A
  let f (x : Point 2) : E := ∑ i, ∑ j, strain (velocity P) x i j • T x i j
  let Z := ∫ x, f x
  change Z = 0
  have hTc (i j) : ContinuousOn (fun x => T x i j) future := fun x hx =>
    (stress_differentiable r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hx i j).continuousAt.continuousWithinAt
  have hfi : Integrable f := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_places (places_compact hP) hPf (strain_continuous P i j)
      (fun x hx => strain_places hP hx i j) (hTc i j)
  have hinner (y : E) (x : Point 2) : ⟪y,f x⟫ = conj (∑ i, ∑ j, strain (velocity P) x i j • ⟪T x i j,y⟫) := by
    simp only [f,inner_sum,map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.coe_smul,inner_smul_right,Complex.real_smul,map_mul,Complex.conj_ofReal,inner_conj_symm]
  have hword {m : ℕ} (l : Fin m → Fin 2) {g : Fin m → RealTest} (hgc : ∀ i, HasCompactSupport ⇑(g i))
      (hs : ∀ i, tsupport ⇑(g i) ⊆ future)
      (hdis : Pairwise fun i j => Disjoint (tsupport ⇑(g i)) (tsupport ⇑(g j))) {X : Space Q}
      (hX : ⇑X =ᵐ[Q.toMeasure] fun ω => ∏ i, ω (componentTest (l i) (g i)))
      (hXf : complexify Q X ∈ Recovery.Plane.futureSpace Q) :
      ⟪place r hν hS ha hl hn hu (nested_le U hV) ht he X,Z⟫ = 0 := by
    rw [← integral_inner hfi]
    simp only [hinner]
    rw [integral_conj,stress_rest r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hg hq hA hM hP hPf l hgc hs hdis hX hXf,
      map_zero]
  have hr := FirstZero.cluster_regular hν hS hp hQ
  let u : space Q := J.toContinuousLinearMap.adjoint Z
  have hu₀ (v : space Q) : ⟪v.val,u.val⟫ = ⟪J v,Z⟫ := ContinuousLinearMap.adjoint_inner_right _ v Z
  have hzero : u = 0 := by
    refine disjoint_total hν hS ha hl hp hQ hn u fun m l g hgc hs hdis => ?_
    obtain ⟨X,hX,hXf⟩ := word_future hr l hgc hs
    have h₁ : (∫ w, star (u.val w) * ((∏ i, w (componentTest (l i) (g i)) : ℝ) : ℂ) ∂Q.toMeasure) =
        ⟪u.val,complexify Q X⟫ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [complexify_ae X,hX] with w h₁ h₂
      rw [h₁,h₂,RCLike.inner_apply,mul_comm]
      rfl
    have h₂ : ⟪u.val,(project Q (complexify Q X)).val⟫ = ⟪u.val,complexify Q X⟫ :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (𝕜 := ℂ)
        (K := Recovery.Plane.planeSpace Q) u (complexify Q X)
    rw [h₁,← h₂]
    exact inner_eq_zero_symm.mp ((hu₀ _).trans (hword l hgc hs hdis hX hXf))
  let L := LinearMap.range J.toLinearMap
  have hLc : IsComplete (L : Set E) := by
    have h : (L : Set E) = Set.range J := rfl
    rw [h]
    exact J.isometry.isUniformInducing.isComplete_range
  let : CompleteSpace L := hLc.completeSpace_coe
  have hTL {x : Point 2} (hx : 0 < x 0) (i j : Fin 3) : T x i j ∈ L := by
    refine hLc.isClosed.mem_of_tendsto (stress_limit r hν hS ha hl hn hu (nested_le U hV) ht he K hp hn' hl' hQ hx i j)
      (.of_forall fun ε => ?_)
    exact ⟨project Q (complexify Q _),rfl⟩
  have hZ : Z ∈ L := by
    rw [← Submodule.orthogonal_orthogonal L,Submodule.mem_orthogonal]
    intro e he'
    rw [← integral_inner hfi]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ places P
    · exact Submodule.inner_left_of_mem_orthogonal (K := L)
        (L.sum_mem fun i _ => L.sum_mem fun j _ => by
          rw [← Complex.coe_smul]
          exact L.smul_mem _ (hTL (hPf hx) i j)) he'
    · have h₀ : f x = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [strain_places hP hx,zero_smul]
      simp only [h₀,inner_zero_right,Pi.zero_apply]
  obtain ⟨v,hv⟩ := hZ
  have h := hu₀ v
  rw [hzero,ZeroMemClass.coe_zero,inner_zero_right] at h
  have hv' : J v = Z := hv
  rw [hv'] at h
  exact inner_self_eq_zero.mp h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
