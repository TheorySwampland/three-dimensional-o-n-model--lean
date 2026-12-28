module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Scale

/-!
# The two magnetic legs of a growing stress insertion

The stencil is sampled once at mesh `1/R`. Its surrounding word is
sampled at the generally different mesh `t/R`. The ratio of the magnetic
units occurs twice, and the ratio of the measured factors occurs once.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical MeasureTheory
open QFTInfra.Lattice.MaximalCorrelation (translate)
open scoped InnerProductSpace

namespace Expansion

variable (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (t : Spacing)

private theorem width_power :
    t.val ^ (-2 * Δ) * (2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) =
      (2 * Real.sqrt 2) ^ (2 * Δ - 3) * t.val⁻¹ ^ 3 := by
  have ht : 0 < t.val := t.property
  rw [← mul_assoc (2 : ℝ), Real.mul_rpow (by positivity) ht.le, mul_left_comm,
    ← Real.rpow_add ht, show -2 * Δ + (2 * Δ - 3) = -(3 : ℝ) by ring, Real.rpow_neg ht.le]
  norm_num

theorem growing_scale (c : Part) (R : ℕ+) :
    multiplier D (ratioMesh t R) c * D.factor c R.val * templateScale Δ B z R =
      splitRatio z D Δ c t R * (-(3 * Δ) / (8 * Real.pi * B)) *
        ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) * (z (ratioMesh t R)).val ^ 2 := by
  have hr : (R.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr R.pos.ne'
  have hz : (z (ratioMesh t R)).val ≠ 0 :=
    (show 0 < (z (ratioMesh t R)).val from (z (ratioMesh t R)).property).ne'
  rw [multiplier, templateScale_eq, splitRatio]
  have ha : (ratioMesh t R).val⁻¹ = t.val⁻¹ * R.val := by simp [ratioMesh, mul_comm]
  rw [ha, div_pow]
  have ht := width_power Δ t
  generalize ((2 * Real.sqrt 2) ^ (2 * Δ - 3)) = q at ht ⊢
  generalize ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3)) = p at ht ⊢
  generalize (t.val ^ (-2 * Δ)) = v at ht ⊢
  field_simp
  rw [mul_assoc _ v p, ht]
  ring

/-- A single dot product in the current magnetic unit gives two real components. -/
private theorem pair_spin (a : Spacing) (σ : SpinConfiguration 2) (x v : Site) :
    (z a).val ^ 2 * ⟪(translate x σ v).val, (translate x σ (-v)).val⟫_ℝ =
      ∑ i : Fin 2, ((z a).val * (σ (x + v)).val i) * ((z a).val * (σ (x - v)).val i) := by
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  change (z a).val ^ 2 * (∑ i : Fin 2, (σ (x + v)).val i * star ((σ (x + -v)).val i)) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [star_trivial, sub_eq_add_neg]
  ring

/-- The reweighted readout before averaging against an arbitrary spectator word. -/
theorem read_growing (R : ℕ → ℕ+) (k : ℕ) (A : Tensor) (c : Part)
    (x : Site) (σ : SpinConfiguration 2) :
    let a := ratioMesh t (R k)
    readTensor Δ B z D a k (component A c) (fun _ => .growing R) (translate x σ) =
      splitRatio z D Δ c t (R k) * (-(3 * Δ) / (8 * Real.pi * B)) *
        ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
          ∑ j : Fin 3, ∑ s : Bool,
            let v := offset (R k).val j s
            weight (component A c) j s * ∑ i : Fin 2, ((z a).val * (σ (x + v)).val i) *
              ((z a).val * (σ (x - v)).val i) := by
  dsimp only
  rw [readTensor_component]

  let a := ratioMesh t (R k)
  let U := translate x σ
  let X : ℝ := ∑ j, ∑ s,
    weight (component A c) j s *
      ⟪(U (offset (R k).val j s)).val, (U (-offset (R k).val j s)).val⟫_ℝ
  have hread : readPart Δ B z D a k A c (.growing R) U =
      multiplier D a c * D.factor c (R k).val * templateScale Δ B z (R k) * X := by
    simp only [readPart, template, stress, templateScale, Pi.smul_apply, smul_eq_mul,
      X, zero_add, zero_sub, mul_assoc]
  rw [hread, growing_scale, mul_assoc _ ((z a).val ^ 2)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm]
  exact congrArg (_ * ·) (pair_spin z a σ x (offset (R k).val j s))

/-- Averaging the expansion is legitimate for every bounded measurable
spectator, including observables supported on either leg of the pair. -/
theorem integral_read_growing (ν : ProbabilityMeasure (SpinConfiguration 2))
    (R : ℕ → ℕ+) (k : ℕ) (A : Tensor) (c : Part) (x : Site)
    {F : Observable} (hF : IsBoundedObservable F) :
    let a := ratioMesh t (R k)
    (∫ σ, readTensor Δ B z D a k (component A c) (fun _ => .growing R) (translate x σ) *
      F σ ∂ν.toMeasure) =
      splitRatio z D Δ c t (R k) * (-(3 * Δ) / (8 * Real.pi * B)) *
        ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
          ∑ j : Fin 3, ∑ s : Bool,
            let v := offset (R k).val j s
            weight (component A c) j s * ∑ i : Fin 2,
              ∫ σ, ((z a).val * (σ (x + v)).val i) * ((z a).val * (σ (x - v)).val i) *
                F σ ∂ν.toMeasure := by
  let a := ratioMesh t (R k)
  let f (j : Fin 3) (s : Bool) (i : Fin 2) (σ : SpinConfiguration 2) :=
    let v := offset (R k).val j s
    ((z a).val * (σ (x + v)).val i) * ((z a).val * (σ (x - v)).val i) * F σ
  have hf (j : Fin 3) (s : Bool) (i : Fin 2) : Integrable (f j s i) ν.toMeasure :=
    ((((coordinate_bounded _ i).smul (z a).val).mul
       ((coordinate_bounded _ i).smul (z a).val)).mul hF).integrable ν
  have hs (j : Fin 3) (s : Bool) : Integrable (fun σ =>
      weight (component A c) j s * ∑ i, f j s i σ) ν.toMeasure :=
    (integrable_finsetSum _ fun i _ => hf j s i).const_mul _
  simp only [read_growing, mul_assoc _ (∑ _ : Fin 3, _) (F _), Finset.sum_mul,
    mul_assoc _ (∑ _ : Fin 2, _) (F _)]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun s _ => hs j s)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun s _ => hs j s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hf j s i)]

end Expansion

/-- Exact finite-mesh split formula for a growing cubic component. The
spectators keep their reference stencils, including at coincident sites. -/
theorem word_growing_component (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Δ B : ℝ) (z : Spacing → Spacing) (D : Calibration) (t : Spacing)
    (R : ℕ → ℕ+) (k : ℕ) (A : Tensor) (c : Part) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor)
    (x : Site) (y : Fin n → Site) :
    let a := ratioMesh t (R k)
    word ν Δ B z D a k
      (Fin.cons (.tensor (component A c) (fun _ => .growing R)) (referenceSlot ∘ l))
      (Fin.cons x y) =
      splitRatio z D Δ c t (R k) *
        ((-(3 * Δ) / (8 * Real.pi * B)) * ((2 * (Real.sqrt 2 * t.val)) ^ (2 * Δ - 3) / 2) *
          ∑ j : Fin 3, ∑ s : Bool,
            let v := offset (R k).val j s
            weight (component A c) j s * ∑ i : Fin 2, word ν Δ B z D a k
              (Fin.cons (.spin i) (Fin.cons (.spin i) (referenceSlot ∘ l)))
              (Fin.cons (x + v) (Fin.cons (x - v) y))) := by
  let a := ratioMesh t (R k)
  let u (i : Fin n) (σ : SpinConfiguration 2) :=
    reading Δ B z D a k (referenceSlot (l i)) (translate (y i) σ)
  have hu (i : Fin n) : IsBoundedObservable (u i) :=
    (reading_bounded Δ B z a k (allowed_referenceSlot D integerMesh (l i))).translate (y i)
  simpa only [word, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, reading, translate,
    Function.comp_apply, add_zero, mul_assoc, u, a] using
    Expansion.integral_read_growing Δ B z D t ν R k A c x (IsBoundedObservable.prod u hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
