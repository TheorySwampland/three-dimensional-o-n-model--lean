module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Approach
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Value
import Mathlib.Tactic.Linarith

/-! The slope of the pair function at one width is the norm of the divergence
of the report vectors. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization mirror_preserving)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Slice
open Pair.Physical (increment localWindow)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology Matrix InnerProductSpace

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

/-- The increment as the norm of a difference quotient at a positive time. -/
theorem increment_norm (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) {τ ρ h : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {ε : Spacing} (hε : ε.val^η ≤ d*τ)
    (hh : 0 < h) (hρ : τ + h ≤ ρ) (j : Fin 3) :
    increment Q W Y k hk (depth A ε.val) ε ρ j h =
      ‖quotient (wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε) 1 (Pi.single 0 ρ)
        (Pi.single (Equiv.swap 0 2 j) 1) (-h)‖ := by
  let F := entry Q W Y k hk (depth A ε.val) ε
  let D := jumps F (Pi.single 0 ρ) (Equiv.swap 0 2 j) h
  obtain ⟨hM,_⟩ := K.fine τ hτ hτ₁ ε.val ε.property hε
  have hc : Covariant Q F := entry_covariant hν hS hp hn' hl' hQ W Y k hk hM ε
  have hfut {x : Point 2} (hx : τ ≤ x 0) (i l : Fin 3) := entry_future hν hS K hp hn' hl' hQ hτ hτ₁ hx hε i l
  have hx₀ : τ ≤ (Pi.single 0 ρ : Point 2) 0 := by
    rw [Pi.single_eq_same]
    linarith only [hρ,hh]
  have hx₁ (a : Fin 3) : τ ≤ (Pi.single 0 ρ - h • Pi.single a 1 : Point 2) 0 := by
    rw [Pi.sub_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul]
    have h₁ : (Pi.single a (1:ℝ) : Point 2) 0 ≤ 1 := by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    have h₂ := mul_le_mul_of_nonneg_left h₁ hh.le
    linarith only [h₂,hρ]
  have hD : complexify Q D ∈ Recovery.Plane.futureSpace Q := by
    simp only [D,jumps,map_sum,map_sub]
    exact Submodule.sum_mem _ fun a _ => Submodule.sub_mem _ (hfut (hx₁ a) _ _) (hfut hx₀ _ _)
  have hsq := place_sq r hν hS ha hl hn hu (nested_le U hV) ht he hD
  rw [hc.jumps_sq (mirror_preserving hν hS hl)] at hsq
  have hplace : place r hν hS ha hl hn hu (nested_le U hV) ht he D =
      quotient (wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε) 1 (Pi.single 0 ρ)
        (Pi.single (Equiv.swap 0 2 j) 1) (-h) := by
    have hpair (x : Point 2) (a b : Fin 3) :
        paired (wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε) x (Pi.single a 1) (Pi.single b 1) =
          wave r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A ε x a b := by
      rw [paired,Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero fun l _ => by
        rw [Pi.single_eq_of_ne hi,zero_mul,zero_smul]) (by simp),
        Finset.sum_eq_single b (fun l _ hl => by rw [Pi.single_eq_of_ne hl,mul_zero,zero_smul]) (by simp),
        Pi.single_eq_same,Pi.single_eq_same,one_mul,one_smul]
    simp only [quotient,Matrix.one_mulVec,hpair,neg_smul,← sub_eq_add_neg]
    let L : Space Q →ₗ[ℝ] Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu) :=
      (((Recovery.Plane.Embedding.j r hν hS ha hl hn hu (nested_le U hV) ht he).toContinuousLinearMap.comp
        (Recovery.Plane.project Q)).restrictScalars ℝ).toLinearMap.comp (complexify Q).toLinearMap
    change L D = _
    simp only [D,jumps,map_sum,map_sub]
    rfl
  rw [hplace] at hsq
  have hinner (i l : Fin 3) (x : Point 2) :
      Pair.Physical.ordinary Q (localWindow W Q ε.val) Y k hk (depth A ε.val) ε 0 x i j l j = ⟪F 0 i j,F x l j⟫_ℝ :=
    (entry_inner hν hS hp hn' hl' hQ W Y k hk hM ε 0 x i j l j).symm
  rw [increment]
  simp only [hinner]
  rw [← hsq,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
