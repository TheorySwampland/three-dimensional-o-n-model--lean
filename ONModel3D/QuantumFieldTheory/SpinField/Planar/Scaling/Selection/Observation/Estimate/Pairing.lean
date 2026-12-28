module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Definition

/-! The actual microscopic tensor and its centered divergence are
paired with the same unsmeared spin product. The two physical factors
differ by exactly one power of the inverse lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete

open Critical NonGaussian Filter MeasureTheory Stress.Fixed Stress.Fixed.Construction
open QFTInfra.LatticeMaximalCorrelation (shift_smul shift_sub shift_shift shift_sum)
open QFTInfra.LatticeMaximalCorrelation renaming shift → move

abbrev Raw := SpinConfiguration 2 → Stress.Tensor

def tensor (a : Spacing) (U : Raw) (i j : Fin 3) : Observable :=
  a.val⁻¹ ^ 3 • (fun σ => U σ i j)

def vector (a : Spacing) (U : Raw) (j : Fin 3) : Observable :=
  a.val⁻¹ ^ 4 • Displacement.divergence U j

def diff (a : Spacing) (i : Fin 3) (f : Site → ℝ) (z : Site) : ℝ :=
  (a.val⁻¹ / 2) * (f (z + Displacement.step i) - f (z - Displacement.step i))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ} {r : ℕ} {B : ℝ} {U : Raw}
    (l : Fin n → Fin 2) (x : Fin n → Site)

def moment (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : Fin n → Fin 2)
    (x : Fin n → Site) (X : Observable) (z : Site) : ℝ :=
  ∫ σ, move z X σ * ∏ j, (σ (x j)).val (l j) ∂ν.toMeasure

theorem local_entry (hU : Construction.Mesh.Local ν U r B) (i j : Fin 3) :
    Displacement.InBox ν r (fun σ => U σ i j) :=
  ⟨hU.measurable i j, (hU.state i j).1, hU.support i j⟩

theorem local_vector (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (a : Spacing) (j : Fin 3) :
    Displacement.InBox ν (r + 1) (vector a U j) :=
  (Displacement.InBox.sum (S := Finset.univ) (fun i _ =>
    (local_entry hU i j).central hν i)).smul _

theorem moment_integrable (hν : IsFreeBoundaryState betaChi ν)
    {X : Observable} (hX : Integrable X ν.toMeasure) (z : Site) :
    Integrable (fun σ => move z X σ * ∏ j, (σ (x j)).val (l j)) ν.toMeasure := by
  refine Integrable.mul_bdd (c := 1) (((Threshold.reflected hν).1.stationary z).integrable_comp_of_integrable
    hX) (continuous_spinProduct (N := 2) l x).aestronglyMeasurable (Eventually.of_forall fun σ => ?_)
  have hs (j : Fin n) : ‖(σ (x j)).val (l j)‖ ≤ 1 :=
    (PiLp.norm_apply_le _ _).trans_eq (mem_sphere_zero_iff_norm.mp (σ (x j)).property)
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hs j)).trans_eq
    (Finset.prod_const_one)

theorem moment_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (d : ℝ)
    (X : Observable) (z : Site) :
    moment ν l x (d • X) z = d * moment ν l x X z := by
  simp only [moment, shift_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem moment_central (hν : IsFreeBoundaryState betaChi ν)
    {X : Observable} (hX : Integrable X ν.toMeasure) (i : Fin 3) (z : Site) :
    moment ν l x (Displacement.central i X) z = (2 : ℝ)⁻¹ *
      (moment ν l x X (z + Displacement.step i) - moment ν l x X (z - Displacement.step i)) := by
  rw [Displacement.central, moment_smul]
  simp only [moment, shift_sub, shift_shift, ← sub_eq_add_neg, Pi.sub_apply, sub_mul]
  rw [integral_sub (moment_integrable l x hν hX _) (moment_integrable l x hν hX _)]

theorem moment_sum (hν : IsFreeBoundaryState betaChi ν) {X : Fin 3 → Observable}
    (hX : ∀ i, Integrable (X i) ν.toMeasure) (z : Site) :
    moment ν l x (∑ i, X i) z = ∑ i, moment ν l x (X i) z := by
  simp only [moment, shift_sum, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => moment_integrable l x hν (hX i) z

theorem moment_vector (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (a : Spacing) (j : Fin 3) (z : Site) :
    moment ν l x (vector a U j) z =
      ∑ i, diff a i (moment ν l x (tensor a U i j)) z := by
  rw [vector, moment_smul, Displacement.divergence, moment_sum l x hν
    (fun i => ((local_entry hU i j).central hν i).memLp.integrable (by norm_num)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [moment_central l x hν ((hU.state i j).1.integrable (by norm_num)), diff,
    tensor, moment_smul, moment_smul]
  ring

theorem moment_trace (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B) (a : Spacing) (z : Site) :
    ∑ i, moment ν l x (tensor a U i i) z = 0 := by
  rw [← moment_sum l x hν (X := fun i => tensor a U i i) (fun i =>
    (((hU.state i i).1.const_smul (a.val⁻¹ ^ 3)).integrable (by norm_num)))]
  have he : (∑ i, tensor a U i i) = 0 := by
    funext σ
    simp only [Finset.sum_apply, tensor, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      Pi.zero_apply]
    exact mul_eq_zero_of_right _ (hU.traceless σ)
  rw [he]
  simp [moment, QFTInfra.LatticeMaximalCorrelation.shift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete
end
