module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Cubic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Cubic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Project
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Free
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallGeometry

/-! A centered free box is preserved by the spatial cubic projection.
The internal average uses the local rotation identity on that box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open OrderedPhase.Wall
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

private theorem free_cubic (β : ℝ) (n : ℕ) : HasCubicSymmetry (XY.freeLaw β (box n)) := by
  intro π ε hε
  exact free_volume_preserving β (XY.aligned 0) (signedPermutation_mapsBonds π ε hε)
    (signedPermutation_bijective π ε hε) (signedPermutation_stable π ε hε n)

private theorem lift_moment (d : Length.Band) {p n : ℕ} (hp : 1 ≤ p)
    {X : Observable} (hx : Continuous X) (hx' : DependsOn X (box n : Set Site))
    {B : ℝ} (hB : lpNorm X p (XY.freeLaw d (box n)).toMeasure ≤ B)
    (c : Part) (i j : Fin 3) :
    MemLp (fun σ => Grid.lift c X σ i j) p (XY.freeLaw d (box n)).toMeasure ∧
      lpNorm (fun σ => Grid.lift c X σ i j) p (XY.freeLaw d (box n)).toMeasure ≤ 48 * B := by
  let ν := XY.freeLaw d (box n)
  let μ := ν.toMeasure
  obtain ⟨hI,hI'⟩ := internal_moment d (box n) hp hx hx'
  let Y (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : SpinConfiguration 2) :=
    internalAverage X (σ ∘ signedPermutation π (Stress.direction ∘ s))
  let a (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :=
    (cubeMatrix π s * polarization c * (cubeMatrix π s).transpose) i j
  let f (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Observable :=
    a π s • Y π s
  have hf (π s) : MemLp (f π s) p μ ∧ lpNorm (f π s) p μ ≤ B := by
    have hm := free_cubic d n π (Stress.direction ∘ s) (fun k => by
      simp only [Function.comp_apply]
      cases s k <;> simp [Stress.direction])
    have hy : lpNorm (Y π s) p μ = lpNorm (internalAverage X) p μ :=
      congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hI.aestronglyMeasurable hm)
    exact Gaussian.scale_moment ⟨hI.comp_measurePreserving hm,hy.le.trans (hI'.trans hB)⟩
      (Grid.entry_bound c π s i j)
  have hs := Gaussian.sum_moment hp (fun π => Gaussian.sum_moment hp (hf π))
  have hL := Gaussian.scale_moment hs (Grid.coeff_bound c)
  norm_num [Fintype.card_perm,Fintype.card_fun,Nat.factorial,← mul_assoc] at hL
  have he : (fun σ => Grid.lift c X σ i j) =
      projectCoefficient c • (fun σ => ∑ π, ∑ s, f π s σ) := by
    funext σ
    simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply congrArg (projectCoefficient c * ·)
    exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => mul_comm (Y π s σ) (a π s)
  rw [he]
  exact hL

theorem tensor_lp (d : Length.Band) {p n : ℕ} (hp : 1 ≤ p) {X : Part → Observable}
    (hx : ∀ c, Continuous (X c) ∧ DependsOn (X c) (box n : Set Site)) {B : ℝ}
    (h : ∀ c, lpNorm (X c) p (XY.freeLaw d (box n)).toMeasure ≤ B) (i j : Fin 3) :
    lpNorm (fun σ => Grid.tensor X σ i j) p (XY.freeLaw d (box n)).toMeasure ≤ 96 * B := by
  have hp' : 1 ≤ (p : ENNReal) := by exact_mod_cast hp
  obtain ⟨hd,hd'⟩ := lift_moment d hp (hx .diagonal).1 (hx .diagonal).2
    (h .diagonal) .diagonal i j
  obtain ⟨_,hs'⟩ := lift_moment d hp (hx .shear).1 (hx .shear).2 (h .shear) .shear i j
  change lpNorm ((fun σ => Grid.lift .diagonal (X .diagonal) σ i j) +
    (fun σ => Grid.lift .shear (X .shear) σ i j)) p (XY.freeLaw d (box n)).toMeasure ≤ _
  exact ((lpNorm_add_le hd hp').trans (add_le_add hd' hs')).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
