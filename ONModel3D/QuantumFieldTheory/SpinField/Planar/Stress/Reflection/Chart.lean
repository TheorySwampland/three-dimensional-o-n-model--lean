module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Translation
public import StressTensor.Primary.Cocycle.Rotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A scaled hyperplane reflection from translations and inversion

The translated Kelvin identity and its derivative are supplied by
`StressTensor.Primary.Cocycle`. Keeping the scalar weights attached to
the original labels allows products with arbitrary numbers of both fields.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

namespace Mirror

open StressTensor.Primary.Cocycle
open UniqueCFT (sqLength sqLength_pos radius_sq radius_pos_of_ne)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor (inversionMatrix)
open StressTensor.TwoPoint (reflection_sq)

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

/-- One linear similarity, on configurations of distinct centers. -/
def Similar (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (Q : Tensor) (s : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n), Function.Injective x →
    G n (transform Q ∘ l) (fun i => s • Q.mulVec (x i)) =
      s ^ (-(∑ i, dimension (fun _ => Δ) (l i))) * G n l x

theorem dimension_transform (Δ : ℝ) (Q : Tensor) (t : Fin 2 ⊕ Tensor) :
    dimension (fun _ => Δ) (transform Q t) = dimension (fun _ => Δ) t := by
  cases t <;> rfl

theorem transform_mul (Q R : Tensor) (t : Fin 2 ⊕ Tensor) :
    transform Q (transform R t) = transform (Q * R) t := by
  cases t <;> simp [transform, Matrix.transpose_mul, Matrix.mul_assoc]

theorem transform_one (t : Fin 2 ⊕ Tensor) : transform (1 : Tensor) t = t := by
  cases t <;> simp [transform]

private def reflected (x : Config 2 n) (l : Fin n → Fin 2 ⊕ Tensor) (i : Fin n) : Fin 2 ⊕ Tensor :=
  transform (inversionMatrix (x i)) (l i)

private def jac (Δ : ℝ) (x : Config 2 n) (l : Fin n → Fin 2 ⊕ Tensor) : ℝ :=
  ∏ i, radius (x i) ^ (2 * dimension (fun _ => Δ) (l i))

private theorem jac_pos {x : Config 2 n} (hx : ∀ i, x i ≠ 0)
    (l : Fin n → Fin 2 ⊕ Tensor) : 0 < jac Δ x l :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos_of_ne _ (hx i)) _

private theorem inv_eq (hi : Inverts G Δ) (l : Fin n → Fin 2 ⊕ Tensor)
    (x : Config 2 n) (hx : Function.Injective x) (he : ∀ i, x i ≠ 0) :
    G n (reflected x l) (UniqueCFT.Kelvin.inv ∘ x) = jac Δ x l * G n l x :=
  hi n l x hx he

private theorem jac_factor {b z : Point 2} (hb : b ≠ 0) (hz : z ≠ 0) (he : z ≠ b) (t : ℝ) :
    radius (chart b z) ^ (2 * t) * (sqLength b ^ t)⁻¹ * radius z ^ (2 * t) =
      radius (z - b) ^ (2 * t) := by
  have hp : 0 < radius b := radius_pos_of_ne _ hb
  have hq : 0 < radius z := radius_pos_of_ne _ hz
  have hd : 0 < radius (z - b) := radius_pos_of_ne _ (sub_ne_zero.mpr he)
  have hy : radius (chart b z) = radius b * radius (z - b) / radius z := chart_radius hb hz he
  have hpow : sqLength b ^ t = radius b ^ (2 * t) := by
    have hs : radius b ^ 2 = sqLength b := radius_sq _
    rw [← hs, ← Real.rpow_natCast_mul hp.le]
    norm_num
  rw [hpow, hy, Real.div_rpow (mul_nonneg hp.le hd.le) hq.le,
    Real.mul_rpow hp.le hd.le]
  have hpb := (Real.rpow_pos_of_pos hp (2 * t)).ne'
  have hpz := (Real.rpow_pos_of_pos hq (2 * t)).ne'
  field_simp

private theorem jac_chart {b : Point 2} {z : Config 2 n} (hb : b ≠ 0)
    (hz : ∀ i, z i ≠ 0) (he : ∀ i, z i ≠ b) (l : Fin n → Fin 2 ⊕ Tensor) :
    jac Δ (chart b ∘ z) l * (sqLength b ^ (-(∑ i, dimension (fun _ => Δ) (l i)))) *
        jac Δ z l = jac Δ (fun i => z i - b) l := by
  simp only [jac, Function.comp_apply, Real.rpow_neg (sqLength_pos hb).le,
    Real.rpow_sum_of_pos (sqLength_pos hb), ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => jac_factor hb (hz i) (he i) _

private theorem chart_step (ht : Translates G) (hi : Inverts G Δ)
    {b : Point 2} {z : Config 2 n} (hb : b ≠ 0) (hd : Function.Injective z)
    (hz : ∀ i, z i ≠ 0) (he : ∀ i, z i ≠ b) (l : Fin n → Fin 2 ⊕ Tensor) :
    G n (transform (inversionMatrix b) ∘ reflected z l) (chart b ∘ z) =
      sqLength b ^ (-(∑ i, dimension (fun _ => Δ) (l i))) *
        G n (reflected z l) (UniqueCFT.Kelvin.inv ∘ z) := by
  let x := fun i => z i - b
  have hx : Function.Injective x := fun _ _ e => hd (sub_left_inj.mp e)
  have hx' (i : Fin n) : x i ≠ 0 := sub_ne_zero.mpr (he i)
  have hc (i : Fin n) : (chart b ∘ z) i ≠ 0 := chart_ne hb (he i)
  have hpos : UniqueCFT.Kelvin.inv ∘ chart b ∘ z =
      fun i => (UniqueCFT.Kelvin.inv ∘ x) i + UniqueCFT.Kelvin.inv b :=
    funext fun i => (sub_eq_iff_eq_add.mp (shift_position hb (hz i) (he i)))
  have hl : reflected (chart b ∘ z) (transform (inversionMatrix b) ∘ reflected z l) =
      reflected x l := by
    funext i
    simp only [reflected, Function.comp_apply, transform_mul, ← Matrix.mul_assoc,
      chain_matrix hb (hz i) (he i)]
    rfl
  have heq := inv_eq hi (transform (inversionMatrix b) ∘ reflected z l) _
    ((chart_injective hb).comp hd) hc
  have hj : jac Δ (chart b ∘ z) (transform (inversionMatrix b) ∘ reflected z l) =
      jac Δ (chart b ∘ z) l := by
    simp only [jac, Function.comp_apply, reflected, dimension_transform]
  have hxt : G n l x = G n l z := by
    simpa only [x, sub_eq_add_neg] using ht n l z hd (-b)
  rw [hl, hj, hpos, ht _ _ _ (UniqueCFT.Kelvin.inv_bijective.1.comp hx) _, inv_eq hi l x hx hx', hxt] at heq
  apply mul_left_cancel₀ (jac_pos (Δ := Δ) hc l).ne'
  rw [← heq, inv_eq hi l z hd hz, ← mul_assoc, ← mul_assoc, jac_chart hb hz he]

private theorem scaled_reflection_clear (ht : Translates G) (hi : Inverts G Δ)
    {b : Point 2} (hb : b ≠ 0) (l : Fin n → Fin 2 ⊕ Tensor)
    {x : Config 2 n} (hd : Function.Injective x)
    (hx : ∀ i, x i ≠ 0) (he : ∀ i, x i ≠ UniqueCFT.Kelvin.inv b) :
    G n (transform (inversionMatrix b) ∘ l)
        (fun i => sqLength b • (inversionMatrix b).mulVec (x i) + b) =
      sqLength b ^ (-(∑ i, dimension (fun _ => Δ) (l i))) * G n l x := by
  let z := UniqueCFT.Kelvin.inv ∘ x
  have hz (i : Fin n) : z i ≠ 0 := mt UniqueCFT.Kelvin.inv_eq_zero.mp (hx i)
  have he' (i : Fin n) : z i ≠ b := by
    intro h
    apply he i
    rw [← h]
    exact (UniqueCFT.Kelvin.inv_inv _).symm
  have hz' : UniqueCFT.Kelvin.inv ∘ z = x := funext fun i => UniqueCFT.Kelvin.inv_inv _
  have hl : reflected z (reflected z l) = l := by
    funext i
    simp only [reflected, transform_mul, reflection_sq (hz i), transform_one]
  have hchart : chart b ∘ z = fun i => sqLength b • (inversionMatrix b).mulVec (x i) + b := by
    funext i
    simp only [Function.comp_apply, chart, StressTensor.Primary.move, z,
      UniqueCFT.Kelvin.inv_inv]
  have h := chart_step ht hi hb (UniqueCFT.Kelvin.inv_bijective.1.comp hd) hz he'
    (reflected z l)
  rw [hl, hz', hchart] at h
  simpa only [reflected, dimension_transform] using h

/-- Translate away from the two poles before applying the chart. The
translation on the output side is independent of the insertion index. -/
theorem scaled_reflection (ht : Translates G) (hi : Inverts G Δ)
    {b : Point 2} (hb : b ≠ 0) : Similar G Δ (inversionMatrix b) (sqLength b) := by
  intro n l x hd
  obtain ⟨t, ht'⟩ := ((Set.finite_range fun i => -x i).union
    (Set.finite_range fun i => UniqueCFT.Kelvin.inv b - x i)).exists_notMem
  let u := fun i => x i + t
  have hu : Function.Injective u := fun _ _ he => hd (add_right_cancel he)
  have hu₀ (i : Fin n) : u i ≠ 0 := by
    intro h
    apply ht'
    refine Or.inl ⟨i, ?_⟩
    exact (eq_neg_of_add_eq_zero_right h).symm
  have hu₁ (i : Fin n) : u i ≠ UniqueCFT.Kelvin.inv b := by
    intro h
    apply ht'
    refine Or.inr ⟨i, ?_⟩
    change UniqueCFT.Kelvin.inv b - x i = t
    rw [← h, show u i = x i + t from rfl, add_sub_cancel_left]
  let y := fun i => sqLength b • (inversionMatrix b).mulVec (x i)
  have hy : Function.Injective y := by
    intro i j hij
    have he := smul_right_injective (Point 2) (sqLength_pos hb).ne' hij
    have he' := congrArg (inversionMatrix b).mulVec he
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, reflection_sq hb,
      Matrix.one_mulVec, Matrix.one_mulVec] at he'
    exact hd he'
  have h := scaled_reflection_clear ht hi hb l hu hu₀ hu₁
  have hpos : (fun i => sqLength b • (inversionMatrix b).mulVec (u i) + b) =
      fun i => y i + (sqLength b • (inversionMatrix b).mulVec t + b) := by
    simp only [u, y, Matrix.mulVec_add, smul_add, add_assoc]
  rw [hpos, ht _ _ y hy _] at h
  rw [show G n l u = G n l x from ht n l x hd t] at h
  exact h

end Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
