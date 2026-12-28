module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Inversion
public import StressTensor.Conservation.Isolate

/-!
# Conservation at every separated position

The divergence of a vector of dimension two transforms with a single
power under the inversion. The transverse profile cancels the terms in
which the weight and the reflection are differentiated. A translation
followed by an inversion moves any one point across a plane from all
the others.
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
open Matrix (mulVec_zero one_mulVec)
open scoped Matrix

variable {G : Mixed} {Δ : ℝ} {n : ℕ} {l : Fin n → Label} {x : Point 2} {y : Config 2 n}

theorem head_open (h : Injective (Fin.cons x y : Config 2 (n + 1))) :
    ∀ᶠ u in 𝓝 x, Injective (Fin.cons u y : Config 2 (n + 1)) := by
  obtain ⟨hx, hy⟩ := Fin.cons_injective_iff.mp h
  have hn (j : Fin n) : x ≠ y j := fun he => hx ⟨j, he.symm⟩
  filter_upwards [eventually_all.mpr fun j => eventually_ne_nhds (hn j)] with u hu
  exact Fin.cons_injective_iff.mpr ⟨fun ⟨j, hj⟩ => hu j hj.symm, hy⟩

theorem divergence_translate (hG : IsVectorKernel G Δ) (l : Fin n → Label)
    (h : Injective (Fin.cons x y : Config 2 (n + 1))) (a : Point 2) :
    divergence G l (x + a) (fun j => y j + a) = divergence G l x y := by
  have hm {u : Point 2} (hu : Injective (Fin.cons u y : Config 2 (n + 1))) :
      Injective (Fin.cons (u + a) fun j => y j + a : Config 2 (n + 1)) := by
    have he : (Fin.cons (u + a) fun j => y j + a : Config 2 (n + 1)) =
        fun k => (Fin.cons u y : Config 2 (n + 1)) k + a := by
      funext k
      refine Fin.cases rfl (fun _ => rfl) k
    rw [he]
    exact fun i j hij => hu (add_right_cancel hij)
  refine Finset.sum_congr rfl fun i _ => ?_
  let L : Fin (n + 1) → Label := Fin.cons (vector i) l
  let F (u : Point 2) := G (n + 1) L (Fin.cons u fun j => y j + a)
  have hd := (hasFDerivAt_comp_add_right (𝕜 := ℝ) (f := F) (x := x) a).mpr
    (head_differentiable hG L (hm h)).hasFDerivAt
  refine congrArg (fun T : Point 2 →L[ℝ] ℝ => T (axis i))
    (hd.congr_of_eventuallyEq ?_).fderiv.symm
  filter_upwards [head_open h] with u hu
  have hs := hG.primary.primary.similarity (n + 1) L _ hu 1 a 1 (by simp) one_pos
  have hl : transform (1 : Frame 2) ∘ L = L := by
    funext k
    rcases hk : L k with v | ⟨p, v⟩
    · simp [hk, transform]
    · simp [hk, transform]
  have hx : (fun k => (1 : ℝ) • (1 : Frame 2).mulVec ((Fin.cons u y : Config 2 (n + 1)) k) + a) =
      Fin.cons (u + a) fun j => y j + a := by
    funext k
    refine Fin.cases ?_ (fun _ => ?_) k <;> simp [one_mulVec]
  rw [hl, hx, Real.one_rpow, one_mul] at hs
  exact hs.symm

/-- The derivative of the inversion along one coordinate. -/
theorem inversion_line (hx : x ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => inversion (x + t • (axis i : Point 2)))
      (fun m => (x ⬝ᵥ x) * profile (axis m) x i) 0 := by
  have hs := (dot_pos hx).ne'
  refine hasDerivAt_pi.mpr fun m => ?_
  have hq := line_derivative (F := fun p : Point 2 => p ⬝ᵥ p) (w := x)
    (by unfold dotProduct; fun_prop) i
  have hq' : HasDerivAt (fun t : ℝ => (x + t • (axis i : Point 2)) ⬝ᵥ (x + t • axis i))
      (2 * x i) 0 := by
    have he : (fun t : ℝ => (x + t • (axis i : Point 2)) ⬝ᵥ (x + t • axis i)) =
        fun t => x ⬝ᵥ x + 2 * t * x i + t ^ 2 := by
      funext t
      have h₁ : (axis i : Point 2) ⬝ᵥ x = x i := by simp [axis]
      have h₂ : x ⬝ᵥ (axis i : Point 2) = x i := by simp [axis]
      have h₃ : (axis i : Point 2) ⬝ᵥ (axis i : Point 2) = 1 := by simp [axis]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        h₁, h₂, h₃]
      ring
    rw [he]
    have h := (((((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const (x i)).const_add
      (x ⬝ᵥ x)).fun_add ((hasDerivAt_id' (0 : ℝ)).fun_pow 2))
    refine h.congr_deriv ?_
    norm_num
  have hm : HasDerivAt (fun t : ℝ => (x + t • (axis i : Point 2)) m) ((axis i : Point 2) m) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const ((axis i : Point 2) m)).const_add (x m)
    rw [one_mul] at h
    exact h
  have h := hm.fun_div hq' (by simpa using hs)
  have he : (fun t : ℝ => inversion (x + t • (axis i : Point 2)) m) =
      fun t => (x + t • (axis i : Point 2)) m / ((x + t • (axis i : Point 2)) ⬝ᵥ (x + t • axis i)) := by
    funext t
    rw [inversion, Pi.smul_apply, smul_eq_mul, radius_sq, inv_mul_eq_div]
  rw [he]
  refine h.congr_deriv ?_
  have h₁ : (axis m : Point 2) ⬝ᵥ x = x m := by simp [axis]
  have h₂ : (axis i : Point 2) m = (axis m : Point 2) i := by
    simp [axis, Pi.single_apply, eq_comm]
  simp only [zero_smul, add_zero, profile, h₁, h₂]
  field_simp

theorem profile_orthogonal (hx : x ≠ 0) (k m : Fin 3) :
    ∑ i : Fin 3, profile (axis k) x i * profile (axis m) x i =
      if k = m then ((x ⬝ᵥ x) ^ 4)⁻¹ else 0 := by
  have hs := (dot_pos hx).ne'
  have h₁ (j : Fin 3) : (axis j : Point 2) ⬝ᵥ x = x j := by simp [axis]
  have h₂ : x ⬝ᵥ x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 := Fin.sum_univ_three _
  simp only [profile, h₁, Fin.sum_univ_three]
  fin_cases k <;> fin_cases m <;> simp [axis] <;> field_simp <;> rw [h₂] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
