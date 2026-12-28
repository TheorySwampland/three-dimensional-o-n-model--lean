module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Translate

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Parity for a weighted affine chain -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

open ProbabilityTheory

variable {I J : Type} [Fintype I] [Fintype J]
    {ν : Law} {T : Table I} {U : Table J} {f : I ≃ J}
    {τ : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2} {s : Posterior.Axis → ℝ}
    {M d : ℝ} {w : Weight I} {v : Weight J}

/-- The coefficient may have an additional sign beyond the product of
the parity signs of its velocity slots. -/
def Transforms (T : Table I) (M : ℝ) (f : I ≃ J) (s : Posterior.Axis → ℝ)
    (d : ℝ) (w : Weight I) (v : Weight J) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 3 → ∀ i : Fin n → I, Included T M n i →
    ∀ b, v n (f ∘ i) b = d * ((∏ j, s (b j)) * w n i b)

theorem chain_transform (h : Posterior.Matches T U f τ s)
    (hτ : MeasurePreserving τ ν.toMeasure ν.toMeasure) (hw : Transforms T M f s d w v)
    {y : I × Fin 2 → ℝ} {z : J × Fin 2 → ℝ} (hy : ∀ i j, z (f i, j) = y (i, j))
    {n : ℕ} (hn : 2 ≤ n) (hn' : n ≤ 3) :
    chain ν M v U z n = d * chain ν M w T y n := by
  have hs := Posterior.relabel_mixed hτ h.signal hy h.velocity
  let e : (Fin n → I) ≃ (Fin n → J) := Equiv.arrowCongr (Equiv.refl _) f
  unfold chain
  rw [← e.sum_comp, mul_left_comm d]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : e i = f ∘ i := rfl
  rw [hi]
  by_cases hI : Included T M n i
  · rw [ite_eq_left ((h.included M n i).mpr hI), ite_eq_left hI, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hw n hn hn' i hI b, hs, mul_assoc d, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [h.unit, Finset.prod_const_one, one_mul]
  · rw [ite_eq_right (mt (h.included M n i).mp hI), ite_eq_right hI, mul_zero]

theorem root_transform (h : Posterior.Matches T U f τ s)
    (hτ : MeasurePreserving τ ν.toMeasure ν.toMeasure) (hw : Transforms T M f s d w v)
    (σ : SpinConfiguration 2) : root ν M v U (τ σ) = d * root ν M w T σ := by
  let p : I × Fin 2 ≃ J × Fin 2 := Equiv.prodCongr f (Equiv.refl _)
  let e := MeasurableEquiv.piCongrLeft (fun _ : J × Fin 2 => ℝ) p
  have hp : MeasurePreserving e (noise I) (noise J) :=
    measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) p
  unfold root
  rw [← hp.integral_comp', ← integral_const_mul d]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have he (i : I) (j : Fin 2) :
      Mesh.Grid.report U (τ σ) (e ξ) (f i, j) = Mesh.Grid.report T σ ξ (i,j) := by
    rw [Mesh.Grid.report, Mesh.Grid.report, h.signal]
    exact congrArg (_ + ·) (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) p ξ (i,j))
  dsimp only [strain]
  rw [chain_transform h hτ hw he le_rfl (by decide),
    chain_transform h hτ hw he (by decide) le_rfl, mul_add]

theorem centered_transform (h : Posterior.Matches T U f τ s)
    (hτ : MeasurePreserving τ ν.toMeasure ν.toMeasure) (hw : Transforms T M f s d w v)
    (σ : SpinConfiguration 2) :
    centered ν (root ν M v U) (τ σ) = d * centered ν (root ν M w T) σ := by
  unfold centered
  rw [← hτ.integral_comp' (root ν M v U)]
  simp only [root_transform h hτ hw, integral_const_mul, mul_sub]

theorem centered_reflect (hν : IsFreeBoundaryState betaChi ν)
    (h : Posterior.Matches T U f Posterior.reflect Posterior.parity)
    (hw : Transforms T M f Posterior.parity d w v) (σ : SpinConfiguration 2) :
    centered ν (root ν M v U) (σ ∘ Neg.neg) = d * centered ν (root ν M w T) σ :=
  centered_transform h (Posterior.reflect_preserving hν) hw σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
