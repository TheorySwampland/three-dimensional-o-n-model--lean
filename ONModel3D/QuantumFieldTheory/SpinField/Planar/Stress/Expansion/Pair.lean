module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Orbit

/-!
# Uncalibrated magnetic tests of a fixed stencil

At the mesh `t/R` take the two slow factors to be one in the exact
expansion. This retains precisely the ratio of magnetic units.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (translate)
open scoped InnerProductSpace

namespace Expansion

/-- The spectators can be any finite magnetic word, without distance restrictions. -/
theorem template_product (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (t : Spacing) (R : ℕ+) (c : Part) {n : ℕ}
    (l : Fin n → Fin 2) (y : Fin n → Site) :
    let a := ratioMesh t R
    (-a.val⁻¹ ^ 3) * (z a).val ^ n *
      (∫ σ, template Δ B z R (polarization c) σ * (∏ p, (σ (y p)).val (l p)) ∂ν.toMeasure) =
      (t.val ^ (-2 * Δ) * ((z (inverseWidth R)).val / (z a).val) ^ 2) *
        ((-(3 * Δ) / (8 * Real.pi * B)) * ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
          ∑ j : Fin 3, ∑ s : Bool, weight (polarization c) j s *
            ∑ i : Fin 2, (z a).val ^ (n + 2) *
              spinMoment ν (Fin.cons i (Fin.cons i l))
                (Fin.cons (offset R.val j s) (Fin.cons (-(offset R.val j s)) y))) := by
  let a := ratioMesh t R
  let D : Calibration := ⟨fun _ => R, fun _ _ => 1, fun _ _ => 0, 0⟩
  let w : ℕ → ℕ+ := fun _ => R
  have h := word_growing_component ν Δ B z D t w 0 (polarization c) c (.inl ∘ l) 0 y
  have hx : word ν Δ B z D a 0
      (Fin.cons (.tensor (component (polarization c) c) (fun _ => .growing w))
        (referenceSlot ∘ .inl ∘ l)) (Fin.cons 0 y) =
      -a.val⁻¹ ^ 3 * (z a).val ^ n *
        (∫ σ, template Δ B z R (polarization c) σ * (∏ p, (σ (y p)).val (l p)) ∂ν.toMeasure) := by
    rw [word, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only
    rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero, reading, readTensor_component]
    have hz : translate 0 σ = σ := by funext u; simp [translate]
    simp only [readPart, component_polarization, hz, Pi.smul_apply, smul_eq_mul, D,
      w, multiplier, div_one, one_mul, Fin.cons_succ, Function.comp_apply, referenceSlot,
      reading, translate, add_zero, Finset.prod_mul_distrib, Fin.prod_const]
    ring
  have hi (i : Fin 2) (v : Site) : word ν Δ B z D a 0
      (Fin.cons (.spin i) (Fin.cons (.spin i) (referenceSlot ∘ .inl ∘ l)))
      (Fin.cons v (Fin.cons (-v) y)) =
        (z a).val ^ (n + 2) * spinMoment ν (Fin.cons i (Fin.cons i l))
          (Fin.cons v (Fin.cons (-v) y)) := by
    simpa only [Fin.comp_cons, referenceSlot] using!
      word_reference_spin ν Δ B z D a 0 (Fin.cons i (Fin.cons i l)) (Fin.cons v (Fin.cons (-v) y))
  dsimp only
  rw [← hx]
  refine h.trans ?_
  simp only [zero_add, zero_sub, component_polarization, show w 0 = R from rfl]
  simp only [splitRatio, div_one, mul_one, show D.factor = (fun _ _ => 1) from rfl]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
  congr 1
  exact Finset.sum_congr rfl fun i _ => hi i (offset R.val j s)

/-- The antipodal two-spin case at any strictly positive physical width. -/
theorem template_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (t : Spacing) (R : ℕ+) (c : Part) (x : Site) :
    let a := ratioMesh t R
    (-a.val⁻¹ ^ 3) * (z a).val ^ 2 *
      (∫ σ, template Δ B z R (polarization c) σ * ((σ x).val 0 * (σ (-x)).val 0) ∂ν.toMeasure) =
      (t.val ^ (-2 * Δ) * ((z (inverseWidth R)).val / (z a).val) ^ 2) *
        ((-(3 * Δ) / (8 * Real.pi * B)) * ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
          ∑ j : Fin 3, ∑ s : Bool, weight (polarization c) j s *
            ∑ i : Fin 2, (z a).val ^ 4 * spinMoment ν ![i,i,0,0]
              ![offset R.val j s, -(offset R.val j s), x, -x]) := by
  simpa only [Fin.prod_univ_two] using!
    template_product ν Δ B z t R c ![0,0] ![x,-x]

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
