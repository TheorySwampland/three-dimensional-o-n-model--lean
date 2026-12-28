module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Action

/-! # The symmetric traceless tensor obtained by the two cubic projections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

/-- A cubic component from its internally averaged scalar reading. -/
def lift (c : Part) (X : Observable) (σ : SpinConfiguration 2) : Tensor :=
  projectCoefficient c • cubicAverage (polarization c) (internalAverage X) σ

/-- The two inequivalent components use different matrix-element normalizations. -/
def tensor (X : Part → Observable) (σ : SpinConfiguration 2) : Tensor :=
  lift .diagonal (X .diagonal) σ + lift .shear (X .shear) σ

private theorem lift_cubic (c : Part) (X : Observable) : CubicTensor (lift c X) := by
  intro σ π s i j
  simp only [lift, Matrix.smul_apply, smul_eq_mul,
    cubicAverage_covariant (polarization c) (internalAverage X) σ π s]
  exact mul_left_comm _ _ _

theorem tensor_cubic (X : Part → Observable) : CubicTensor (tensor X) := by
  intro σ π s i j
  simp only [tensor, Matrix.add_apply, lift_cubic _ _ σ π s, mul_add]

private theorem lift_invariant {X : Observable} (hX : IsCylinderProbe X)
    (c : Part) (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (σ τ : SpinConfiguration 2)
    (e : ∀ x, (τ x).val = O (σ x).val) : lift c X τ = lift c X σ := by
  have he (θ : Site → Site) : internalAverage X (τ ∘ θ) = internalAverage X (σ ∘ θ) :=
    hX.internalAverage.orthogonal O _ _ (fun x => e (θ x))
  simp only [lift, cubicAverage, he]

private theorem trace_zero (c : Part) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) :
    (cubeMatrix π s * polarization c * (cubeMatrix π s).transpose).trace = 0 := by
  have he (b : Bool) : (direction b : ℝ) * direction b = 1 := by
    cases b <;> norm_num [direction]
  simp only [Matrix.trace, Matrix.diag_apply, cubeMatrix_conjugate, he, one_mul]
  rw [Equiv.sum_comp π (fun i => polarization c i i)]
  cases c <;> norm_num [polarization, Fin.sum_univ_three]

theorem tensor_trace (X : Part → Observable) (σ : SpinConfiguration 2) :
    (tensor X σ).trace = 0 := by
  simp only [tensor, lift, cubicAverage, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum,
    trace_zero, smul_zero, Finset.sum_const_zero, add_zero]

private theorem lift_symmetric (c : Part) (X : Observable) (σ : SpinConfiguration 2) :
    (lift c X σ).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp only [lift, cubicAverage, Matrix.sum_apply, Matrix.smul_apply, cubeMatrix_conjugate]
  congr 1
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun s _ => ?_
  rw [mul_comm (direction (s j) : ℝ) (direction (s i) : ℝ),
    (polarization_symm c).apply (π i) (π j)]

theorem tensor_symmetric (X : Part → Observable) (σ : SpinConfiguration 2) :
    (tensor X σ).IsSymm :=
  (lift_symmetric .diagonal _ _).add (lift_symmetric .shear _ _)

private theorem entry_bound (c : Part) (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool)
    (i j : Fin 3) :
    |(cubeMatrix π s * polarization c * (cubeMatrix π s).transpose) i j| ≤ 1 := by
  have hd (b : Bool) : |(direction b : ℝ)| = 1 := by cases b <;> simp [direction]
  rw [cubeMatrix_conjugate, abs_mul, abs_mul, hd, hd, one_mul, one_mul]
  generalize π i = a
  generalize π j = b
  cases c <;> fin_cases a <;> fin_cases b <;> norm_num [polarization]

private theorem coeff_bound (c : Part) : |projectCoefficient c| ≤ 1 := by
  cases c <;> norm_num [projectCoefficient, contraction, polarization, Fin.sum_univ_three]

variable {ν : Law} {r : ℕ} {B : ℝ} {X : Observable}

private theorem controlled_lift (hν : IsFreeBoundaryState betaChi ν)
    (hX : Controlled ν r B X) (c : Part) (i j : Fin 3) :
    Controlled ν r (48 * B) (fun σ => lift c X σ i j) := by
  let f := fun (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (σ : SpinConfiguration 2) =>
    (cubeMatrix π s * polarization c * (cubeMatrix π s).transpose) i j *
      internalAverage X (σ ∘ signedPermutation π (direction ∘ s))
  have hf (π s) : Controlled ν r (1 * B) (f π s) :=
    ((hX.internal hν).comp hν π s).mul_le (entry_bound c π s i j)
  have hB := hX.nonneg
  have hs := Controlled.sum (fun π σ => ∑ s, f π s σ) (by positivity)
    (fun π => Controlled.sum (f π) (by positivity) (hf π))
  have hi := hs.mul_le (coeff_bound c)
  norm_num [Fintype.card_perm, Fintype.card_fun, Nat.factorial, ← mul_assoc] at hi
  simp only [lift, Matrix.smul_apply, smul_eq_mul, cubicAverage, Matrix.sum_apply]
  convert hi using 1
  funext σ
  congr 1
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem controlled_tensor (hν : IsFreeBoundaryState betaChi ν) {Y : Part → Observable}
    (hY : ∀ c, Controlled ν r B (Y c)) (i j : Fin 3) :
    Controlled ν r (96 * B) (fun σ => tensor Y σ i j) := by
  let t : Bool → Part := fun b => if b then .diagonal else .shear
  have hB := (hY .diagonal).nonneg
  have hs := Controlled.sum (fun b σ => lift (t b) (Y (t b)) σ i j) (by positivity)
    (fun b => controlled_lift hν (hY (t b)) (t b) i j)
  norm_num [Fintype.sum_bool, t, ← mul_assoc] at hs
  exact hs

theorem local_tensor (hν : IsFreeBoundaryState betaChi ν) {Y : Part → Observable}
    (hY : ∀ c, Controlled ν r B (Y c)) : Local ν (tensor Y) r (96 * B) := by
  have ht := controlled_tensor hν hY
  have hi (c : Part) : IsCylinderProbe (Y c) :=
    ⟨(hY c).bounded, r, (hY c).support⟩
  refine ⟨tensor_cubic Y, tensor_trace Y, fun i j => (ht i j).bounded.1,
    fun i j => (ht i j).support, ?_, ?_, ?_⟩
  · intro O σ τ e
    simp only [tensor, lift_invariant (hi _) _ O σ τ e]
  · intro k hk i j
    have h := ht i j
    have hb := h.bounded
    refine ⟨hb.integrable _, (sq_le_sq₀ (integral_nonneg fun _ => abs_nonneg _) h.nonneg).mp ?_⟩
    have hsq := (bounded_sq hb.abs).integrable (freeCube k)
    have hs := sq_average_le (hb.abs.integrable _) hsq
    simp only [sq_abs] at hs
    exact hs.trans (h.moment _ (Or.inr ⟨k, hk, rfl⟩))
  · intro i j
    have h := ht i j
    exact ⟨(memLp_two_iff_integrable_sq h.bounded.1.aestronglyMeasurable).mpr
      ((bounded_sq h.bounded).integrable ν), Real.sqrt_le_iff.mpr
        ⟨h.nonneg, h.moment ν (Or.inl rfl)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
