module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound
import Mathlib.Tactic.Ring

/-!
# Cubic projection of a displacement array

A common rotation of all spins commutes with each displacement. A signed
permutation of the lattice also moves the cell index. Reindexing the
finite sum yields one projected array for both the displaced sum and
the total, with the vector representation on the three first moments.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

abbrev CubeAction := Equiv.Perm (Fin 3) × (Fin 3 → Bool)

def permuteCell (g : CubeAction) : Site ≃ Site where
  toFun := signedPermutation g.1 (direction ∘ g.2)
  invFun := signedPermutation g.1.symm (direction ∘ (g.2 ∘ g.1.symm))
  left_inv u := by
    funext i
    cases h : g.2 (g.1.symm i) <;> simp [signedPermutation, h, direction]
  right_inv u := by
    funext i
    cases h : g.2 i <;> simp [signedPermutation, h, direction]

theorem permuteCell_add (g : CubeAction) (u v : Site) : permuteCell g (u + v) = permuteCell g u + permuteCell g v := by
  funext i
  simp [permuteCell, signedPermutation, mul_add]

theorem permuteCell_neg (g : CubeAction) (u : Site) : permuteCell g (-u) = -permuteCell g u := by
  funext i
  simp [permuteCell, signedPermutation]

theorem permuteCell_back_neg (g : CubeAction) (u : Site) :
    (permuteCell g).symm (-u) = -(permuteCell g).symm u := by
  apply (permuteCell g).injective
  rw [permuteCell_neg, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem permuteCell_mem (g : CubeAction) {r : ℕ} {u : Site} (hu : u ∈ box r) : permuteCell g u ∈ box r :=
  signedPermutation_mem_box _ _ hu

theorem permuteCell_back_mem (g : CubeAction) {r : ℕ} {u : Site} (hu : u ∈ box r) :
    (permuteCell g).symm u ∈ box r :=
  signedPermutation_mem_box _ _ hu

theorem sum_permuteCell (g : CubeAction) (r : ℕ) (f : Site → ℝ) :
    (∑ u ∈ box r, f (permuteCell g u)) = ∑ u ∈ box r, f u := by
  refine Finset.sum_equiv (permuteCell g) (fun u => ⟨permuteCell_mem g, ?_⟩) (fun _ _ => rfl)
  intro hu
  simpa only [Equiv.symm_apply_apply] using permuteCell_back_mem g hu

def cellWeight (p : Part) (g : CubeAction) : ℝ :=
  projectCoefficient p * contraction (polarization p)
    (cubeMatrix g.1 g.2 * polarization p * (cubeMatrix g.1 g.2).transpose)

def projectCost (p : Part) : ℝ := ∑ g, |cellWeight p g|

theorem projectCost_eq (p : Part) : projectCost p = projectionCost p (polarization p) := by
  simp only [projectCost, projectionCost, cellWeight, Fintype.sum_prod_type, abs_mul, Finset.mul_sum]

theorem projectCost_pos (p : Part) : 0 < projectCost p := by
  let g : CubeAction := (Equiv.refl _, fun _ => true)
  have he : cubeMatrix g.1 g.2 = 1 := by
    ext i j
    simp [g, cubeMatrix, Matrix.one_apply, direction]
  have hp : 0 < |cellWeight p g| := by
    rw [cellWeight, he, Matrix.transpose_one, one_mul, mul_one]
    cases p <;> norm_num [projectCoefficient, polarization_norm]
  exact hp.trans_le (Finset.single_le_sum (f := fun t => |cellWeight p t|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ g))

theorem project_cell_formula (p : Part) (X : Observable) (σ : SpinConfiguration 2) :
    project p X σ = ∑ g, cellWeight p g * X (σ ∘ permuteCell g) := by
  rw [← projectAlong_polarization, projectAlong_apply]
  simp only [Fintype.sum_prod_type, cellWeight, Finset.mul_sum, mul_assoc]
  rfl

def projectArray (p : Part) (W : Site → Observable) (u : Site) : Observable :=
  fun σ => ∑ g, cellWeight p g * internalAverage (W ((permuteCell g).symm u)) (σ ∘ permuteCell g)

variable {r : ℕ} {W : Site → Observable}

theorem average_box_sum (h : ∀ u ∈ box r, IsBoundedObservable (W u))
    (σ : SpinConfiguration 2) :
    internalAverage (∑ u ∈ box r, W u) σ = ∑ u ∈ box r, internalAverage (W u) σ := by
  have hi (u) (hu : u ∈ box r) : Integrable
      (fun g => W u (rotateConfig (spinAction g) σ)) (uniformGroup 2).toMeasure := by
    obtain ⟨hm, C, hC⟩ := h u hu
    have hg := hm.comp ((continuous_group_config 2).comp
      (continuous_id.prodMk (continuous_const (y := σ)))).measurable
    exact Integrable.of_bound hg.aestronglyMeasurable C
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hC _))
  simp only [internalAverage, Finset.sum_apply, integral_finsetSum _ hi]

theorem project_total (p : Part) (h : ∀ u ∈ box r, IsBoundedObservable (W u)) :
    project p (internalAverage (total r W)) = total r (projectArray p W) := by
  funext σ
  rw [project_cell_formula]
  simp only [total, average_box_sum h, Finset.sum_apply, projectArray]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  conv_rhs => rw [← sum_permuteCell g r]
  simp only [Equiv.symm_apply_apply, Finset.mul_sum]

theorem project_shiftSum (p : Part) (h : ∀ u ∈ box r, IsBoundedObservable (W u)) :
    project p (internalAverage (shiftSum r W)) = shiftSum r (projectArray p W) := by
  let U : Site → Observable := fun u σ => W u (moveSpin u σ)
  have hu (u) (he : u ∈ box r) : IsBoundedObservable (U u) := (h u he).translate _
  have he (g : CubeAction) (σ : SpinConfiguration 2) (u : Site) :
      internalAverage (U u) (σ ∘ permuteCell g) =
        internalAverage (W u) (moveSpin (permuteCell g u) σ ∘ permuteCell g) := by
    have eq : moveSpin u (σ ∘ permuteCell g) = moveSpin (permuteCell g u) σ ∘ permuteCell g := by
      funext v
      exact congrArg σ (permuteCell_add g u v)
    exact congrArg (internalAverage (W u)) eq
  funext σ
  rw [project_cell_formula]
  change (∑ g, cellWeight p g * internalAverage (∑ u ∈ box r, U u) (σ ∘ permuteCell g)) = _
  simp only [average_box_sum hu, shiftSum, Finset.sum_apply, projectArray]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  conv_rhs => rw [← sum_permuteCell g r]
  simp only [Equiv.symm_apply_apply, Finset.mul_sum, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
