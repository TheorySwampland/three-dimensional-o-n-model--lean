module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Project
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Project

/-! Each of the two cubic projections contributes at most forty-eight
copies of the scalar norm to a Cartesian stress entry. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open Stress.Fixed.Construction.Mesh
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {p : ℕ} {μ : Measure (SpinConfiguration 2)} {B : ℝ}

private theorem scale_moment {X : Observable}
    (hX : MemLp X p μ ∧ lpNorm X p μ ≤ B) {c : ℝ} (hc : |c| ≤ 1) :
    MemLp (c • X) p μ ∧ lpNorm (c • X) p μ ≤ B := by
  refine ⟨hX.1.const_smul c,?_⟩
  rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left lpNorm_nonneg hc).trans hX.2

private theorem sum_moment {ι : Type*} [Fintype ι] (hp : 1 ≤ p)
    {F : ι → Observable} (hF : ∀ k, MemLp (F k) p μ ∧ lpNorm (F k) p μ ≤ B) :
    MemLp (fun σ => ∑ k, F k σ) p μ ∧
      lpNorm (fun σ => ∑ k, F k σ) p μ ≤ (Fintype.card ι : ℝ) * B := by
  have hp' : 1 ≤ (p : ENNReal) := by exact_mod_cast hp
  have hm := memLp_finsetSum' Finset.univ (fun k _ => (hF k).1)
  have h := lpNorm_sum_le (s := Finset.univ) (fun k _ => (hF k).1) hp'
  have he : (fun σ => ∑ k, F k σ) = ∑ k, F k := by
    funext σ
    rw [Finset.sum_apply]
  rw [he, show (Fintype.card ι : ℝ) * B = ∑ _ : ι, B by simp]
  exact ⟨hm,h.trans (Finset.sum_le_sum fun k _ => (hF k).2)⟩

private theorem lift_moment (d : Length.Band) (hp : 1 ≤ p) {X : Observable}
    (hx : Continuous X) (hB : lpNorm X p (XY.freeState d).toMeasure ≤ B)
    (c : Part) (i j : Fin 3) :
    MemLp (fun σ => Grid.lift c X σ i j) p (XY.freeState d).toMeasure ∧
      lpNorm (fun σ => Grid.lift c X σ i j) p (XY.freeState d).toMeasure ≤ 48 * B := by
  let ν := XY.freeState d
  let μ := ν.toMeasure
  have hX : MemLp X p μ := hx.memLp_of_hasCompactSupport (.of_compactSpace _)
  obtain ⟨hI,hI'⟩ := internal_moment (Length.input d).symmetric hp hx.measurable hX
  let Y (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : SpinConfiguration 2) :=
    internalAverage X (σ ∘ signedPermutation π (Stress.direction ∘ s))
  let a (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :=
    (cubeMatrix π s * polarization c * (cubeMatrix π s).transpose) i j
  let f (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Observable :=
    a π s • Y π s
  have hf (π s) : MemLp (f π s) p μ ∧ lpNorm (f π s) p μ ≤ B := by
    have hm := (Length.input d).reflected.cubic π (Stress.direction ∘ s) (fun k => by
      simp only [Function.comp_apply]
      cases s k <;> simp [Stress.direction])
    have hy : lpNorm (Y π s) p μ = lpNorm (internalAverage X) p μ :=
      congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hI.aestronglyMeasurable hm)
    refine scale_moment ⟨hI.comp_measurePreserving hm,hy.le.trans (hI'.trans hB)⟩ ?_
    exact Grid.entry_bound c π s i j
  have hs := sum_moment hp (fun π => sum_moment hp (hf π))
  have hL := scale_moment hs (Grid.coeff_bound c)
  norm_num [Fintype.card_perm,Fintype.card_fun,Nat.factorial,← mul_assoc] at hL
  have he : (fun σ => Grid.lift c X σ i j) =
      projectCoefficient c • (fun σ => ∑ π, ∑ s, f π s σ) := by
    funext σ
    simp only [Grid.lift,cubicAverage,Matrix.smul_apply,Matrix.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply congrArg (projectCoefficient c * ·)
    exact Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => mul_comm (Y π s σ) (a π s)
  rw [he]
  exact hL

theorem tensor_lp (d : Length.Band) {p : ℕ} (hp : 1 ≤ p) {X : Part → Observable}
    (hx : ∀ c, Continuous (X c)) {B : ℝ}
    (h : ∀ c, lpNorm (X c) p (XY.freeState d).toMeasure ≤ B) (i j : Fin 3) :
    lpNorm (fun σ => Grid.tensor X σ i j) p (XY.freeState d).toMeasure ≤ 96 * B := by
  have hp' : 1 ≤ (p : ENNReal) := by exact_mod_cast hp
  obtain ⟨hd,hd'⟩ := lift_moment d hp (hx .diagonal) (h .diagonal) .diagonal i j
  obtain ⟨_,hs'⟩ := lift_moment d hp (hx .shear) (h .shear) .shear i j
  change lpNorm ((fun σ => Grid.lift .diagonal (X .diagonal) σ i j) +
    (fun σ => Grid.lift .shear (X .shear) σ i j)) p (XY.freeState d).toMeasure ≤ _
  exact ((lpNorm_add_le hd hp').trans (add_le_add hd' hs')).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
