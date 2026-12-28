module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Position

/-! The full rooted sum and its first position term.
All Gaussian reports are averaged against the same independent noise.
Centering costs at most one more copy of the affine error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I} {r : ℕ} {M : ℝ}

theorem Table.positionAverage_zero (x : I → Point 2) (J : Jet)
    {S : I × Fin 2 → Observable} {V : I → Label → Fin 2 → Observable}
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hi : ∀ i b j, Integrable (V i b j) ν.toMeasure) :
    Integrable (positionAverage x ν S V J) ν.toMeasure ∧
      (∫ σ, positionAverage x ν S V J σ ∂ν.toMeasure) = 0 := by
  have he := positionAverage_ae x J hS hV hi
  rw [integrable_congr he, integral_congr_ae he]
  have hp (i : I) (b : Label) := noiseScore_zero hS hV (hi i b)
  have hj (i : I) : Integrable (row (x i) J (noiseScore ν S V i)) ν.toMeasure :=
    integrable_finsetSum' _ fun b _ => (hp i b).1.smul _
  refine ⟨integrable_finsetSum' _ fun i _ => hj i, ?_⟩
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ fun i _ => hj i]
  apply Finset.sum_eq_zero
  intro i _
  simp only [row, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ fun b _ => (hp i b).1.const_mul _]
  exact Finset.sum_eq_zero fun b _ => by rw [integral_const_mul, (hp i b).2, mul_zero]

/-- Sum all possible root choices in the same finite table. -/
def fullRead (T : Grid.Table I) (ν : Grid.Law) (M : ℝ) (c : Part) : Observable :=
  ∑ j, Grid.root ν M c {T with root := j}

/-- Error after the first affine term, as a function of the entire report. -/
def errorAt (T : Grid.Table I) (ν : Grid.Law) (M : ℝ) (c : Part) (y : I × Fin 2 → ℝ) : ℝ :=
  let D := Table.ofPosterior T.pos ν T.signal T.velocity y
  let J := affineJet (polarization c)
  let V := affineFlux (polarization c)
  D.pairError J + D.tripleError J (V 0) - defect T ν y M J V

def positionRead (T : Grid.Table I) (ν : Grid.Law) (c : Part) : Observable :=
  Table.positionAverage T.pos ν T.signal T.velocity (affineJet (polarization c))

variable (ν) (c : Part) (hM : 1 ≤ M)
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site))

include hS hV in
theorem positionRead_zero :
    Integrable (positionRead T ν c) ν.toMeasure ∧
      (∫ σ, positionRead T ν c σ ∂ν.toMeasure) = 0 :=
  Table.positionAverage_zero _ _ (fun u => (hS u).1) (fun i b j => (hV i b j).1)
    (fun i b j => (hV i b j).integrable ν)

include hM hS hV hs

theorem fullRead_integrable : Integrable (fullRead T ν M c) ν.toMeasure :=
  integrable_finsetSum' _ fun i _ => (Grid.all_roots_integrable ν c hM hS hV hs i).2

theorem fullRead_centered : Grid.centered ν (fullRead T ν M c) =
    ∑ j, Grid.centered ν (Grid.root ν M c {T with root := j}) := by
  funext σ
  simp only [Grid.centered, fullRead, Finset.sum_apply, Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun i _ => (Grid.all_roots_integrable ν c hM hS hV hs i).2]

theorem fullRead_identity :
    fullRead T ν M c - positionRead T ν c =ᵐ[ν.toMeasure]
      fun σ => ∫ ξ, errorAt T ν M c (Grid.report T σ ξ) ∂Grid.noise I := by
  have he : ∀ᵐ σ ∂ν.toMeasure, ∀ i b,
      Integrable (fun ξ => sampledScore ν T.signal T.velocity i b (σ, ξ)) (Grid.noise I) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun b =>
      (sampledScore_zero (fun u => (hS u).1) (fun i b j => (hV i b j).1)
        (fun j => (hV i b j).integrable ν)).1.prod_right_ae
  filter_upwards [he] with σ hσ
  let P := fun ξ => (Table.ofPosterior T.pos ν T.signal T.velocity (Grid.report T σ ξ)).positionSum
    (affineJet (polarization c))
  let R := fun j ξ => Grid.strain ν M c {T with root := j} (Grid.report T σ ξ)
  have hi (j) : Integrable (R j) (Grid.noise I) :=
    (Grid.all_roots_integrable ν c hM hS hV hs j).1 σ
  have hp : Integrable P (Grid.noise I) := by
    let J := affineJet (polarization c)
    let u := fun i b => value (globalProbe (T.pos i) b) (J (T.pos i))
    change Integrable (fun ξ => ∑ i, ∑ b,
      u i b * sampledScore ν T.signal T.velocity i b (σ, ξ)) (Grid.noise I)
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun b _ =>
      (hσ i b).const_mul _
  simp only [Pi.sub_apply, fullRead, Finset.sum_apply]
  change (∑ j, ∫ ξ, R j ξ ∂Grid.noise I) - (∫ ξ, P ξ ∂Grid.noise I) = _
  rw [← integral_finsetSum _ fun i _ => hi i,
    ← integral_sub (integrable_finsetSum _ fun i _ => hi i) hp]
  exact integral_congr_ae (.of_forall fun ξ => grid_identity T ν (Grid.report T σ ξ) M c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
