module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Tensor
import Mathlib.Tactic.Ring

/-! The pairings of the limit tensor at two positive times depend on the
points only through the separation of one point from the reflection of the
other, and they are invariant under orthogonal transformations. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization mirror_preserving)
open Equator.Loop.Time
open Slice
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law (motion)
open Stress.Fixed.Construction.Response (mesh)
open Selection.Letter.Packet.Field.Annulus (move)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace Matrix

variable {Q : FieldLaw 2} {F : Point 2 → Fin 3 → Fin 3 → Space Q}

private theorem exchange {E : Type*} [AddCommMonoid E] (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → E) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  have h (i) : ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ j, f i j k l := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
  simp only [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

theorem Covariant.paired_turn (hF : Covariant Q F) (O : Tensor) (hO : Oᵀ * O = 1) (x u v : Point 2) :
    Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) (hF.turns O hO) (paired F x u v) =
      paired F (O *ᵥ x) (O *ᵥ u) (O *ᵥ v) := by
  have h₁ : Lp.compMeasurePreservingₗᵢ ℝ (motion 0 O hO) (hF.turns O hO) (paired F x u v) =
      ∑ i, ∑ j, ∑ k, ∑ l, ((O k i * u i) * (O l j * v j)) • F (O *ᵥ x) k l := by
    simp only [paired,map_sum,map_smul,hF.turn,Parity.rotate,Finset.smul_sum,smul_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    congr 1
    ring
  rw [h₁,exchange]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul_sum,Finset.sum_smul]

theorem Covariant.paired_move (hF : Covariant Q F) (x y u v : Point 2) :
    Lp.compMeasurePreservingₗᵢ ℝ (Selection.Letter.Packet.Field.Annulus.move x) (hF.moves x)
      (paired F y u v) = paired F (x+y) u v := by
  simp only [paired,map_sum,map_smul,hF.move]

/-- The pairing of two real functionals depends on the separation. -/
theorem Covariant.paired_pair (hF : Covariant Q F) (x y u v w z : Point 2) :
    ⟪paired F x u v,paired F y w z⟫_ℝ = ⟪paired F 0 u v,paired F (y-x) w z⟫_ℝ := by
  have h₁ := hF.paired_move x 0 u v
  have h₂ := hF.paired_move x (y-x) w z
  rw [add_zero] at h₁
  rw [add_sub_cancel] at h₂
  rw [← h₁,← h₂,LinearIsometry.inner_map_map]

theorem Covariant.paired_invariant (hF : Covariant Q F) (O : Tensor) (hO : Oᵀ * O = 1)
    (x u v w z : Point 2) :
    ⟪paired F 0 (O *ᵥ u) (O *ᵥ v),paired F (O *ᵥ x) (O *ᵥ w) (O *ᵥ z)⟫_ℝ =
      ⟪paired F 0 u v,paired F x w z⟫_ℝ := by
  have h₁ := hF.paired_turn O hO 0 u v
  rw [Matrix.mulVec_zero] at h₁
  rw [← h₁,← hF.paired_turn O hO,LinearIsometry.inner_map_map]

theorem Covariant.paired_flip (hF : Covariant Q F)
    (hθ : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) (x u v : Point 2) :
    Lp.compMeasurePreservingₗᵢ ℝ zeroMirror hθ (paired F x u v) =
      paired F (timeFlip *ᵥ x) (timeFlip *ᵥ u) (timeFlip *ᵥ v) := by
  rw [← hF.paired_turn _ timeFlip_orthogonal]
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (paired F x u v) hθ,
    Lp.coeFn_compMeasurePreserving (paired F x u v) (hF.turns _ timeFlip_orthogonal)] with ω h₁ h₂
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [Function.comp_apply,Function.comp_apply,zeroMirror_motion]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {p : RealTest} {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)}
    {A η d B : ℝ}

/-- The pairings of the limit tensor are limits of real pairings of the
report tensors. -/
theorem stress_pairing (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {x y : Point 2} (hx : 0 < x 0) (hy : 0 < y 0) (u v w q : Point 2) :
    Tendsto (fun ε : Spacing => ((⟪paired (entry Q W Y k hk (depth A ε.val) ε) 0 (timeFlip *ᵥ u) (timeFlip *ᵥ v),
        paired (entry Q W Y k hk (depth A ε.val) ε) (y - timeFlip *ᵥ x) w q⟫_ℝ : ℝ) : ℂ)) widths
      (𝓝 ⟪paired (stress r hν hS ha hl hn hu hv ht he W Y k hk A) x u v,
        paired (stress r hν hS ha hl hn hu hv ht he W Y k hk A) y w q⟫_ℂ) := by
  have hlim {x : Point 2} (hx : 0 < x 0) (u v : Point 2) :
      Tendsto (fun ε => paired (wave r hν hS ha hl hn hu hv ht he W Y k hk A ε) x u v) widths
        (𝓝 (paired (stress r hν hS ha hl hn hu hv ht he W Y k hk A) x u v)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (stress_limit r hν hS ha hl hn hu hv ht he K hp hn' hl' hQ hx i j).const_smul (u i * v j)
  have hwave (ε : Spacing) (x u v : Point 2) :
      paired (wave r hν hS ha hl hn hu hv ht he W Y k hk A ε) x u v =
        place r hν hS ha hl hn hu hv ht he (paired (entry Q W Y k hk (depth A ε.val) ε) x u v) := by
    let L : Space Q →L[ℝ] Light.Plane.Hilbert hν hv (ht.mono_left hu) :=
      (((Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he).toContinuousLinearMap.comp
        (Recovery.Plane.project Q)).restrictScalars ℝ).comp (complexify Q)
    change _ = L _
    simp only [paired,map_sum,map_smul]
    rfl
  refine ((hlim hx u v).inner (𝕜 := ℂ) (hlim hy w q)).congr' ?_
  let τ := min 1 (min (x 0) (y 0))
  have hτ : 0 < τ := lt_min one_pos (lt_min hx hy)
  filter_upwards [widths_small K.rate (mul_pos K.room hτ)] with ε hε
  obtain ⟨hM,_⟩ := K.fine τ hτ (min_le_left _ _) ε.val ε.property hε
  have hc := entry_covariant hν hS hp hn' hl' hQ W Y k hk hM ε
  have hfut {x : Point 2} (hx : τ ≤ x 0) (u v : Point 2) :
      complexify Q (paired (entry Q W Y k hk (depth A ε.val) ε) x u v) ∈ Recovery.Plane.futureSpace Q := by
    simp only [paired,map_sum]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    have h := entry_future hν hS K hp hn' hl' hQ hτ (min_le_left _ _) hx hε i j
    rw [map_smul]
    have h₂ := (Recovery.Plane.futureSpace Q).smul_mem ((u i * v j : ℝ) : ℂ) h
    rwa [Complex.coe_smul] at h₂
  rw [hwave,hwave,place_inner r hν hS ha hl hn hu hv ht he
    (hfut ((min_le_right _ _).trans (min_le_left _ _)) u v)
    (hfut ((min_le_right _ _).trans (min_le_right _ _)) w q),
    hc.paired_flip,hc.paired_pair]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
