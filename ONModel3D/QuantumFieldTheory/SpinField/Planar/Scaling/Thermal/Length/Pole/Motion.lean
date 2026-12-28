module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Origin

/-! Translate a finite star together with its marked vertex. A spatial
isometry sends it to the same star at the new centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open MeasureTheory StatisticalMechanics PhaseDiagram NonGaussian Dipole
open Ring.Lattice.Certificate
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped ComplexConjugate

def cube (s : ℕ) (c : Site) := move c (box s)

theorem mem_cube {s : ℕ} {x c : Site} : x ∈ cube s c ↔ ‖x-c‖ ≤ (s:ℝ) := by
  rw [cube, ← Critical.mem_box_norm, ← mem_move c (x-c), add_sub_cancel]

theorem centre_mem (s : ℕ) (c : Site) : c ∈ cube s c := by
  simp [mem_cube]

theorem cube_zero (s : ℕ) : cube s 0 = box s := by
  ext x
  simp [mem_cube, Critical.mem_box_norm]

theorem cube_image (s : ℕ) (c : Site) {f : Site → Site} (hf : Isometry f) :
    (cube s c).image f = cube s (f c) := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    rw [mem_cube, ← dist_eq_norm, hf.dist_eq, dist_eq_norm]
    exact mem_cube.mp hx
  · rw [Finset.card_image_of_injective _ hf.injective]
    simp only [cube, move, Finset.card_map, le_refl]

abbrev field (s : ℕ) (t : ℝ) (c : Site) := mark (cube s c) c t

def kernel (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : ℕ) (t : ℝ)
    (c d : Site) : ℝ := realPair ν (field s t c) (field s t d)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem field_map (s : ℕ) (t : ℝ) (c : Site) {f : Site → Site}
    (hf : Isometry f) (σ : SpinConfiguration 2) :
    field s t (f c) σ = field s t c (σ ∘ f) := by
  simp only [field, mark, Ring.Lattice.Certificate.weight, Ring.Lattice.Certificate.score,
    ← cube_image s c hf, Finset.sum_image hf.injective.injOn]
  rfl

theorem kernel_map {f : Site → Site} (hf : Isometry f)
    (hm : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ f) ν.toMeasure ν.toMeasure)
    (s : ℕ) (t : ℝ) (c d : Site) :
    kernel ν s t (f c) (f d) = kernel ν s t c d := by
  let H := fun σ => (field s t c σ * conj (field s t d σ)).re
  have hc : Continuous H := Complex.continuous_re.comp ((continuous_mark _ _ _).mul
    (Complex.continuous_conj.comp (continuous_mark _ _ _)))
  have he := integral_map hm.aemeasurable (f := H) (by rw [hm.map_eq]; exact hc.aestronglyMeasurable)
  rw [hm.map_eq] at he
  simp only [kernel, realPair, field_map s t c hf, field_map s t d hf]
  exact he.symm

theorem kernel_shift (hr : IsReflectionPositiveState ν.toMeasure)
    (s : ℕ) (t : ℝ) (x c d : Site) :
    kernel ν s t (x+c) (x+d) = kernel ν s t c d :=
  kernel_map (f := fun y => x+y) (Isometry.of_dist_eq fun _ _ => dist_add_left _ _ _)
    (hr.stationary x) s t c d

theorem mean_shift (hr : IsReflectionPositiveState ν.toMeasure)
    (s : ℕ) (t : ℝ) (c : Site) :
    mean ν (cube s c) c t = mean ν (cube s 0) 0 t := by
  let f := fun x => c + x
  have hi : Isometry f := Isometry.of_dist_eq fun _ _ => dist_add_left _ _ _
  have hm := hr.stationary c
  have he := integral_map hm.aemeasurable
    (f := fun σ => Ring.Lattice.Certificate.weight (cube s 0) 0 t (Ring.Lattice.Certificate.phase σ)) (by
      rw [hm.map_eq]
      exact ((Ring.Lattice.Certificate.continuous_weight _ _ _).comp Ring.Lattice.Certificate.continuous_phase).aestronglyMeasurable)
  rw [hm.map_eq] at he
  have hc : f 0 = c := add_zero _
  simp only [mean, ← hc, ← cube_image s 0 hi, Ring.Lattice.Certificate.weight, Ring.Lattice.Certificate.score,
    Finset.sum_image hi.injective.injOn]
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
end
