module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Correlation

/-!
# Conformal correlations of the splitting kernel

The divergence of the inverted word is a combination of divergences of
the original word. Together with the plane case this gives conservation
at every slot. The mixed kernel of magnetic pairs therefore has all the
properties of a conserved primary current. Only the magnetic scaling
limit and the bounded twist enter.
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
open Stress.Geometry (radius_pos radius_sq reflection_apply)
open StressTensor.Conservation (isolate)
open scoped Matrix

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {l : Fin n → Label} {x : Point 2} {y : Config 2 n}

theorem reflection_profile (hx : x ≠ 0) (i k : Fin 3) :
    (reflection x *ᵥ (axis i : Point 2)) k = radius x ^ 4 * profile (axis k) x i := by
  have hs := (dot_pos hx).ne'
  have h₁ (j : Fin 3) : (axis j : Point 2) ⬝ᵥ x = x j := by simp [axis]
  have h₂ : x ⬝ᵥ (axis i : Point 2) = x i := by simp [axis]
  have h₃ : (axis i : Point 2) k = (axis k : Point 2) i := by
    simp [axis, Pi.single_apply, eq_comm]
  have h₄ : radius x ^ 4 = (x ⬝ᵥ x) ^ 2 := by rw [← radius_sq, ← pow_mul]
  have hr : reflection x *ᵥ (axis i : Point 2) =
      axis i - ((2 / radius x ^ 2) * (x ⬝ᵥ (axis i : Point 2))) • x := reflection_apply x (axis i)
  rw [hr, h₄, profile, h₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h₂, h₃, radius_sq]
  field_simp

/-- The current in the first slot after an inversion, as a sum over components. -/
theorem head_inversion (hG : IsVectorKernel G Δ) (l : Fin n → Label)
    (h : Injective (Fin.cons x y : Config 2 (n + 1))) (hx : x ≠ 0) (hy : ∀ j, y j ≠ 0)
    (i : Fin 3) : G (n + 1) (Fin.cons (vector i) l) (Fin.cons x y) =
      (∏ j, radius (y j) ^ (2 * dimension (fun _ => Δ) (l j)))⁻¹ *
        ∑ k : Fin 3, profile (axis k) x i *
          G (n + 1) (Fin.cons (vector k) fun j => transform (reflection (y j)) (l j))
            (Fin.cons (inversion x) fun j => inversion (y j)) := by
  let l' : Fin n → Label := fun j => transform (reflection (y j)) (l j)
  let y' : Config 2 n := fun j => inversion (y j)
  let c := ∏ j, radius (y j) ^ (2 * dimension (fun _ => Δ) (l j))
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ =>
    (Real.rpow_pos_of_pos (radius_pos (hy j)) _).ne'
  have hr := (pow_pos (radius_pos hx) 4).ne'
  have hall : ∀ k, (Fin.cons x y : Config 2 (n + 1)) k ≠ 0 := Fin.cases hx hy
  have hs := hG.primary.primary.inversion (n + 1) (Fin.cons (vector i) l) _ h hall
  have hl : (fun k => transform (reflection ((Fin.cons x y : Config 2 (n + 1)) k))
      ((Fin.cons (vector i) l : Fin (n + 1) → Label) k)) =
      Fin.cons (.inr ((), reflection x *ᵥ (axis i : Point 2))) l' := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have hp : inversion ∘ (Fin.cons x y : Config 2 (n + 1)) = Fin.cons (inversion x) y' := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have hd : Injective (Fin.cons (inversion x) y' : Config 2 (n + 1)) := by
    rw [← hp]
    exact inversion_injective h hall
  have hw : radius x ^ (2 * dimension (fun _ => Δ) (vector i)) = radius x ^ 4 := by
    change radius x ^ (2 * ((2 : ℕ) : ℝ)) = _
    rw [← Real.rpow_natCast]
    norm_num
  rw [hl, hp, Fin.prod_univ_succ] at hs
  simp only [Fin.cons_zero, Fin.cons_succ, hw] at hs
  have hlin := hG.linear (n + 1) (Fin.cons (vector i) l') _ hd 0
  simp only [Fin.update_cons_zero] at hlin
  have he := linear_sum hlin (reflection x *ᵥ (axis i : Point 2))
  simp only [reflection_profile hx] at he
  have hsum := he.symm.trans hs
  rw [eq_inv_mul_iff_mul_eq₀ hc]
  refine mul_left_cancel₀ hr ?_
  rw [← mul_assoc]
  refine hsum.symm.trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _

/-- Vanishing divergence passes from the inverted word to the original one. -/
theorem divergence_inversion (hG : IsVectorKernel G Δ) (l : Fin n → Label)
    (h : Injective (Fin.cons x y : Config 2 (n + 1))) (hx : x ≠ 0) (hy : ∀ j, y j ≠ 0)
    (hz : divergence G (fun j => transform (reflection (y j)) (l j)) (inversion x)
      (fun j => inversion (y j)) = 0) : divergence G l x y = 0 := by
  let l' : Fin n → Label := fun j => transform (reflection (y j)) (l j)
  let y' : Config 2 n := fun j => inversion (y j)
  let c := ∏ j, radius (y j) ^ (2 * dimension (fun _ => Δ) (l j))
  let H (k : Fin 3) (u : Point 2) := G (n + 1) (Fin.cons (vector k) l') (Fin.cons u y')
  let D (k m : Fin 3) := fderiv ℝ (H k) (inversion x) (axis m)
  have hall : ∀ k, (Fin.cons x y : Config 2 (n + 1)) k ≠ 0 := Fin.cases hx hy
  have hd : Injective (Fin.cons (inversion x) y' : Config 2 (n + 1)) := by
    have hp : (Fin.cons (inversion x) y' : Config 2 (n + 1)) =
        fun k => inversion ((Fin.cons x y : Config 2 (n + 1)) k) := by
      funext k
      exact Fin.cases rfl (fun _ => rfl) k
    rw [hp]
    exact inversion_injective h hall
  have hH (k i : Fin 3) : HasDerivAt (fun t : ℝ => H k (inversion (x + t • (axis i : Point 2))))
      (∑ m : Fin 3, (x ⬝ᵥ x) * profile (axis m) x i * D k m) 0 := by
    have hf : HasFDerivAt (H k) (fderiv ℝ (H k) (inversion x))
        (inversion (x + (0 : ℝ) • (axis i : Point 2))) := by
      rw [zero_smul, add_zero]
      exact (head_differentiable hG _ hd).hasFDerivAt
    refine (hf.comp_hasDerivAt 0 (inversion_line hx i)).congr_deriv ?_
    have hl : IsLinearMap ℝ fun v : Point 2 => fderiv ℝ (H k) (inversion x) v :=
      ⟨map_add _, map_smul _⟩
    exact linear_sum hl _
  have hline (i : Fin 3) : fderiv ℝ
      (fun u => G (n + 1) (Fin.cons (vector i) l) (Fin.cons u y)) x (axis i) =
      c⁻¹ * ∑ k : Fin 3, (fderiv ℝ (fun p => profile (axis k) p i) x (axis i) * H k (inversion x) +
        profile (axis k) x i * ∑ m : Fin 3, (x ⬝ᵥ x) * profile (axis m) x i * D k m) := by
    refine (line_derivative (head_differentiable hG (Fin.cons (vector i) l) h) i).unique ?_
    have hs := (HasDerivAt.fun_sum (u := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      (line_derivative ((profile_smooth hx (axis k) i (m := 1)).differentiableAt
        (by norm_num)) i).fun_mul (hH k i)).const_mul c⁻¹
    simp only [zero_smul, add_zero] at hs
    refine hs.congr_of_eventuallyEq ?_
    have hc : ContinuousAt (fun t : ℝ => x + t • (axis i : Point 2)) 0 := by fun_prop
    have ht : Tendsto (fun t : ℝ => x + t • (axis i : Point 2)) (𝓝 0) (𝓝 x) := by
      simpa only [zero_smul, add_zero] using hc.tendsto
    filter_upwards [ht.eventually (head_open h), ht.eventually (eventually_ne_nhds hx)] with t h₁ h₂
    exact head_inversion hG l h₁ h₂ hy i
  have hz' : ∑ k, D k k = 0 := hz
  simp only [divergence, hline, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [mul_eq_zero]
  right
  have h₁ : ∑ i : Fin 3, ∑ k : Fin 3,
      fderiv ℝ (fun p => profile (axis k) p i) x (axis i) * H k (inversion x) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul, profile_divergence hx, zero_mul]
  have h₂ : ∑ i : Fin 3, ∑ k : Fin 3, profile (axis k) x i *
      ∑ m : Fin 3, (x ⬝ᵥ x) * profile (axis m) x i * D k m = 0 := by
    have he : ∑ i : Fin 3, ∑ k : Fin 3, profile (axis k) x i *
        ∑ m : Fin 3, (x ⬝ᵥ x) * profile (axis m) x i * D k m =
        ∑ k : Fin 3, ∑ m : Fin 3, (x ⬝ᵥ x) * D k m *
          ∑ i : Fin 3, profile (axis k) x i * profile (axis m) x i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by ring
    rw [he]
    simp only [profile_orthogonal hx, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.sum_mul, ← Finset.mul_sum, hz', zero_mul]
  rw [h₁, h₂, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
