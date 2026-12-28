module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Inversion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Direction

/-!
# Covariance of two vector insertions

The hypotheses on the mixed kernel are primary covariance, reflection
positivity and linearity. A similarity acts on both polarizations by
the same matrix, and the inversion by two different reflections.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open ScalarCurrentKernel (transform dimension)
open Stress.Geometry (radius_pos radius_sq radius_smul reflection_apply reflection_orthogonal)
open Matrix
open scoped Matrix

variable {G : Mixed} {Δ r : ℝ} {Q : Frame 2} {u v x y w : Point 2}

/-- Primary covariance and linearity of the currents, without conservation. -/
structure IsVectorKernel (G : Mixed) (Δ : ℝ) : Prop where
  primary : IsPrimaryCorrelation G (dimension fun _ => Δ) transform
  linear : ∀ n (l : Fin n → Label) (x : Config 2 n), Injective x → ∀ i,
    IsLinearMap ℝ fun u : Point 2 => G n (update l i (.inr ((), u))) x

/-- Two currents with polarizations u and v. -/
def two (G : Mixed) (u v x y : Point 2) : ℝ := G 2 ![.inr ((), u), .inr ((), v)] ![x, y]

theorem pair_injective (h : x ≠ y) : Injective ![x, y] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

theorem two_left (hG : IsVectorKernel G Δ) (h : x ≠ y) (v : Point 2) :
    IsLinearMap ℝ fun u => two G u v x y := by
  have hl := hG.linear 2 ![.inr ((), 0), .inr ((), v)] _ (pair_injective h) 0
  have he (u : Point 2) : update (![.inr ((), 0), .inr ((), v)] : Fin 2 → Label) 0 (.inr ((), u)) =
      ![.inr ((), u), .inr ((), v)] := by
    funext k
    fin_cases k <;> rfl
  simp only [he] at hl
  exact hl

theorem two_right (hG : IsVectorKernel G Δ) (h : x ≠ y) (u : Point 2) :
    IsLinearMap ℝ fun v => two G u v x y := by
  have hl := hG.linear 2 ![.inr ((), u), .inr ((), 0)] _ (pair_injective h) 1
  have he (v : Point 2) : update (![.inr ((), u), .inr ((), 0)] : Fin 2 → Label) 1 (.inr ((), v)) =
      ![.inr ((), u), .inr ((), v)] := by
    funext k
    fin_cases k <;> rfl
  simp only [he] at hl
  exact hl

theorem two_similar (hG : IsVectorKernel G Δ) (h : x ≠ y) (hQ : Q.transpose * Q = 1) (hr : 0 < r)
    (b u v : Point 2) :
    two G (Q *ᵥ u) (Q *ᵥ v) (r • Q *ᵥ x + b) (r • Q *ᵥ y + b) = (r ^ 4)⁻¹ * two G u v x y := by
  have hs := hG.primary.primary.similarity 2 ![.inr ((), u), .inr ((), v)] _
    (pair_injective h) Q b r hQ hr
  have hl : transform Q ∘ (![.inr ((), u), .inr ((), v)] : Fin 2 → Label) =
      ![.inr ((), Q *ᵥ u), .inr ((), Q *ᵥ v)] := by
    funext k
    fin_cases k <;> rfl
  have hx : (fun i => r • Q.mulVec (![x, y] i) + b) = ![r • Q *ᵥ x + b, r • Q *ᵥ y + b] := by
    funext k
    fin_cases k <;> rfl
  have hw : r ^ (-(∑ i, dimension (fun _ => Δ)
      ((![.inr ((), u), .inr ((), v)] : Fin 2 → Label) i))) = (r ^ 4)⁻¹ := by
    rw [Fin.sum_univ_two]
    change r ^ (-(((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ))) = _
    rw [Real.rpow_neg hr.le, ← Real.rpow_natCast]
    norm_num
  rw [hl, hx, hw] at hs
  exact hs

theorem two_inversion (hG : IsVectorKernel G Δ) (h : x ≠ y) (hx : radius x = 1)
    (hy : radius y = 1) (u v : Point 2) :
    two G (reflection x *ᵥ u) (reflection y *ᵥ v) x y = two G u v x y := by
  have hn {p : Point 2} (hp : radius p = 1) : p ≠ 0 := by
    rintro rfl
    simp [radius] at hp
  have hi {p : Point 2} (hp : radius p = 1) : inversion p = p := by
    rw [inversion, hp, one_pow, inv_one, one_smul]
  have hs := hG.primary.primary.inversion 2 ![.inr ((), u), .inr ((), v)] _
    (pair_injective h) (fun i => by fin_cases i <;> [exact hn hx; exact hn hy])
  have hl : (fun i => transform (reflection (![x, y] i))
      ((![.inr ((), u), .inr ((), v)] : Fin 2 → Label) i)) =
      ![.inr ((), reflection x *ᵥ u), .inr ((), reflection y *ᵥ v)] := by
    funext k
    fin_cases k <;> rfl
  have hx' : inversion ∘ ![x, y] = ![x, y] := by
    funext k
    fin_cases k <;> [exact hi hx; exact hi hy]
  rw [hl, hx', Fin.prod_univ_two] at hs
  simp only [cons_val_zero, cons_val_one, hx, hy, Real.one_rpow, one_mul] at hs
  exact hs

theorem linear_sum {f : Point 2 → ℝ} (hf : IsLinearMap ℝ f) (v : Point 2) :
    f v = ∑ i : Fin 3, v i * f (axis i) := by
  refine linear_ext (k := 3) (g := fun v => ∑ i : Fin 3, v i * f (axis i)) hf ⟨fun u v => ?_, fun c v => ?_⟩ (fun c => ?_) v
  · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  · rw [Finset.sum_eq_single c (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
      (fun h => (h (Finset.mem_univ c)).elim), Pi.single_eq_same, one_mul]
    rfl

theorem axis_ne (i : Fin 3) : (axis i : Point 2) ≠ 0 := by
  intro h
  have := congrFun h i
  simp [axis] at this

theorem flip_axis (i j : Fin 3) :
    reflection (axis i : Point 2) *ᵥ axis j = if j = i then -axis j else axis j := by
  refine (reflection_apply (axis i) (axis j)).trans ?_
  rw [radius_axis]
  split_ifs with h
  · subst h
    funext k
    simp [axis, Pi.single_apply]
    split_ifs <;> norm_num
  · funext k
    simp [axis, Pi.single_apply, h]

/-- An orthogonal matrix taking the first axis to a given unit vector. -/
theorem exists_turn (hw : radius w = 1) :
    ∃ Q : Frame 2, Q.transpose * Q = 1 ∧ Q *ᵥ (axis 0 : Point 2) = w := by
  by_cases h : (axis 0 : Point 2) - w = 0
  · exact ⟨1, by simp, by rw [one_mulVec]; exact sub_eq_zero.mp h⟩
  · refine ⟨reflection (axis 0 - w), reflection_unit h, ?_⟩
    refine (reflection_apply _ _).trans ?_
    have h₁ : (axis 0 : Point 2) ⬝ᵥ axis 0 = 1 := by simp [axis]
    have h₂ : w ⬝ᵥ w = 1 := by rw [← radius_sq, hw, one_pow]
    have hr := (pow_pos (radius_pos h) 2).ne'
    have hs : radius ((axis 0 : Point 2) - w) ^ 2 = 2 * (((axis 0 : Point 2) - w) ⬝ᵥ axis 0) := by
      rw [radius_sq]
      simp only [sub_dotProduct, dotProduct_sub, h₁, h₂, dotProduct_comm (axis 0 : Point 2) w]
      ring
    have hc : 2 / radius ((axis 0 : Point 2) - w) ^ 2 * (((axis 0 : Point 2) - w) ⬝ᵥ axis 0) = 1 := by
      rw [div_mul_eq_mul_div, ← hs, div_self hr]
    rw [hc, one_smul]
    abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
