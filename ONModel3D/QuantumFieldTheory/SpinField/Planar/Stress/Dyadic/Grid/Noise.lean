module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Evidence

/-! # Moments of the independent noise and the report vector -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open ProbabilityTheory

/-- Dimension plus one permits dummy coordinates as well as an empty sum. -/
def dimension (I : Type) [Fintype I] : ℝ :=
  1 + (Fintype.card (I × Fin 2) : ℝ)

theorem one_le_dimension (I : Type) [Fintype I] : 1 ≤ dimension I :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem dimension_pos (I : Type) [Fintype I] : 0 < dimension I :=
  zero_lt_one.trans_le (one_le_dimension I)

theorem card_le_dimension (I : Type) [Fintype I] : (Fintype.card I : ℝ) ≤ dimension I := by
  simp only [dimension, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]

/-- Twelfth moments of the individual channels control the square of the
third power in the cumulant estimate. -/
def twelfth {J : Type} [Fintype J] (v : J → ℝ) : ℝ := ∑ i, (v i) ^ 12

theorem twelfth_nonneg {J : Type} [Fintype J] (v : J → ℝ) : 0 ≤ twelfth v :=
  Finset.sum_nonneg fun _ _ => by positivity

variable {I : Type} [Fintype I]

private theorem le_twelfth {J : Type} [Fintype J] (v : J → ℝ) (i : J) :
    (v i ^ 2) ^ 6 ≤ twelfth v := by
  rw [← pow_mul]
  exact Finset.single_le_sum (f := fun j => v j ^ 12)
    (fun _ _ => by positivity) (Finset.mem_univ i)

/-- The estimate is pointwise and pays for the entire dimension. No
independence between spin windows is needed. -/
theorem size_six (x ξ : I × Fin 2 → ℝ) [Nonempty I] :
    Posterior.size (fun u => x u + ξ u) ^ 6 ≤
      (5 * dimension I) ^ 6 * (1 + twelfth x + twelfth ξ) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun u => x u ^ 2)
    Finset.univ_nonempty
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun u => ξ u ^ 2)
    Finset.univ_nonempty
  let A := max 1 (max (x i ^ 2) (ξ j ^ 2))
  have ha : 1 ≤ A := le_max_left _ _
  have hx (u) : x u ^ 2 ≤ A := (hi u (Finset.mem_univ _)).trans
    ((le_max_left _ _).trans (le_max_right _ _))
  have hξ (u) : ξ u ^ 2 ≤ A := (hj u (Finset.mem_univ _)).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hb : A ^ 6 ≤ 1 + twelfth x + twelfth ξ := by
    have hp := twelfth_nonneg x
    have hq := twelfth_nonneg ξ
    unfold A
    rcases le_total (max (x i ^ 2) (ξ j ^ 2)) 1 with h | h
    · rw [max_eq_left h, one_pow]
      linarith
    rw [max_eq_right h]
    rcases le_total (x i ^ 2) (ξ j ^ 2) with h' | h'
    · rw [max_eq_right h']
      linarith [le_twelfth ξ j]
    · rw [max_eq_left h']
      linarith [le_twelfth x i]
  have hs : Posterior.size (fun u => x u + ξ u) ≤ 5 * dimension I * A := by
    have hs' : ∀ u, (x u + ξ u) ^ 2 ≤ 4 * A := fun u => by
      nlinarith [hx u, hξ u, sq_nonneg (x u - ξ u)]
    have hs'' := Finset.sum_le_sum (s := Finset.univ) fun u _ => hs' u
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs''
    unfold Posterior.size dimension
    nlinarith [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ)
      (Fintype.card (I × Fin 2)))]
  refine (pow_le_pow_left₀ (Posterior.size_pos _).le hs 6).trans ?_
  rw [mul_pow (5 * dimension I)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

def noiseMoment : ℝ := ∫ x : ℝ, x ^ 12 ∂gaussianReal 0 1

theorem noiseMoment_nonneg : 0 ≤ noiseMoment :=
  integral_nonneg fun _ => by positivity

theorem noise_integral (I : Type) [Fintype I] :
    Integrable twelfth (noise I) ∧
      (∫ ξ, twelfth ξ ∂noise I) = Fintype.card (I × Fin 2) * noiseMoment := by
  let F := fun x : ℝ => x ^ 12
  have hi : Integrable F (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x => x)
      (by simp [integrableExpSet_fun_id_gaussianReal]) 12
  have hp (u : I × Fin 2) :
      MeasurePreserving (fun ξ : I × Fin 2 → ℝ => ξ u) (noise I) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : I × Fin 2 => gaussianReal 0 1) u
  have hu (u : I × Fin 2) : (∫ ξ, F (ξ u) ∂noise I) = noiseMoment := by
    have he := integral_map (hp u).aemeasurable (f := F)
      ((measurable_id.pow_const 12).aestronglyMeasurable)
    rw [(hp u).map_eq] at he
    exact he.symm
  have hg (u : I × Fin 2) : Integrable (fun ξ => F (ξ u)) (noise I) :=
    (hp u).integrable_comp_of_integrable hi
  refine ⟨integrable_finsetSum _ (fun u _ => hg u), ?_⟩
  unfold twelfth
  rw [integral_finsetSum _ (fun u _ => hg u)]
  simp only [hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
