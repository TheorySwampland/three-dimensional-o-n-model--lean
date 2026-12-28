module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition

/-! Preserving a finite Gaussian table under relabeling and changes of the velocity signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open Critical NonGaussian MeasureTheory Mesh.Grid
open QFTInfra.Foundation ProbabilityTheory

variable {I J : Type} [Fintype I] [Fintype J] {ν : Law}
    {T : Table I} {U : Table J} {f : I ≃ J}
    {τ : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2} {a : Axis → ℝ}

/-- A reindexed table with matched stochastic and geometric data. -/
structure Matches (T : Table I) (U : Table J) (f : I ≃ J)
    (τ : SpinConfiguration 2 ≃ᵐ SpinConfiguration 2) (a : Axis → ℝ) : Prop where
  root : U.root = f T.root
  distance : ∀ i j, Critical.Interaction.radius (U.pos (f i) - U.pos (f j)) =
    Critical.Interaction.radius (T.pos i - T.pos j)
  signal : ∀ i j σ, U.signal (f i, j) (τ σ) = T.signal (i, j) σ
  velocity : ∀ i b j σ, U.velocity (f i) b j (τ σ) = a b * T.velocity i b j σ
  unit : ∀ b, a b * a b = 1
  weight : ∀ n A (i : Fin n → I) (b : Fin n → Axis),
    Mesh.Chain.weight n A (U.pos ∘ (f ∘ i)) b =
      (∏ k, a (b k)) * Mesh.Chain.weight n A (T.pos ∘ i) b

omit [Fintype I] [Fintype J] in
theorem Matches.included (h : Matches T U f τ a) (M : ℝ) (n : ℕ) (i : Fin n → I) :
    Included U M n (f ∘ i) ↔ Included T M n i := by
  have hi : Function.Injective (f ∘ i) ↔ Function.Injective i :=
    ⟨fun hp _ _ he => hp (congrArg f he), f.injective.comp⟩
  simp only [Included, h.root, hi, Function.comp_apply, Equiv.apply_eq_iff_eq, h.distance]

theorem Matches.chain_eq (h : Matches T U f τ a)
    (hτ : MeasurePreserving τ ν.toMeasure ν.toMeasure) (M : ℝ) (c : Part)
    {y : I × Fin 2 → ℝ} {z : J × Fin 2 → ℝ} (hy : ∀ i j, z (f i, j) = y (i, j))
    (n : ℕ) : chain ν M c U z n = chain ν M c T y n := by
  have hs := relabel_mixed hτ h.signal hy h.velocity
  let e : (Fin n → I) ≃ (Fin n → J) := Equiv.arrowCongr (Equiv.refl _) f
  unfold chain
  rw [← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : e i = f ∘ i := rfl
  rw [hi]
  by_cases hI : Included T M n i
  · rw [ite_eq_left ((h.included M n i).mpr hI), ite_eq_left hI]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h.weight, hs, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    simp only [h.unit, Finset.prod_const_one, one_mul]
  · rw [ite_eq_right (mt (h.included M n i).mp hI), ite_eq_right hI]

theorem Matches.root_eq (h : Matches T U f τ a)
    (hτ : MeasurePreserving τ ν.toMeasure ν.toMeasure) (M : ℝ) (c : Part)
    (σ : SpinConfiguration 2) : Mesh.Grid.root ν M c U (τ σ) = Mesh.Grid.root ν M c T σ := by
  let p : I × Fin 2 ≃ J × Fin 2 := Equiv.prodCongr f (Equiv.refl _)
  let w := MeasurableEquiv.piCongrLeft (fun _ : J × Fin 2 => ℝ) p
  have hp : MeasurePreserving w (noise I) (noise J) :=
    measurePreserving_piCongrLeft (fun _ => gaussianReal 0 1) p
  unfold Mesh.Grid.root
  rw [← hp.integral_comp']
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have he (i : I) (j : Fin 2) :
      Mesh.Grid.report U (τ σ) (w ξ) (f i, j) = Mesh.Grid.report T σ ξ (i,j) := by
    rw [Mesh.Grid.report, Mesh.Grid.report, h.signal]
    exact congrArg (_ + ·) (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) p ξ (i,j))
  exact congrArg₂ (· + ·) (h.chain_eq hτ M c he 2) (h.chain_eq hτ M c he 3)

theorem Matches.centered_eq (h : Matches T U f τ a)
    (hτ : MeasurePreserving τ ν.toMeasure ν.toMeasure) (M : ℝ) (c : Part)
    (σ : SpinConfiguration 2) :
    centered ν (Mesh.Grid.root ν M c U) (τ σ) = centered ν (Mesh.Grid.root ν M c T) σ := by
  unfold centered
  rw [← hτ.integral_comp' (Mesh.Grid.root ν M c U)]
  simp only [h.root_eq hτ M c]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
