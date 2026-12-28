module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
public import UniqueCFT.Conformal.Flow
public import Mathlib.Data.Matrix.Basis

/-! Transfer a derivative from a compact velocity to a collision mask. The
polarization and separated conservation identities cancel all derivatives of the
kernel. No values or derivatives at coincidences are prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped ContDiff Topology

namespace WardFlux

open QFTInfra.CFT
open Fixed.Construction.Response (transpose_integrable)

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {x : Point 2} {y : Config 2 n}
  {v : Fin 3 → RealTest} {m : Point 2 → ℝ}

/-- A single stress component with fixed magnetic colors and centers. -/
def entry (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (y : Config 2 n) (i j : Fin 3) (x : Point 2) : ℝ :=
  G (n+1) (Fin.cons (.inr (Matrix.single i j 1)) (.inl ∘ l)) (Fin.cons x y)

/-- Smoothness as the stress center varies away from the magnetic points. -/
theorem entry_smooth (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (i j : Fin 3) :
    ContDiffAt ℝ ∞ (entry G l y i j) x := by
  have h : ContDiff ℝ ∞ (fun u : Point 2 => (Fin.cons u y : Config 2 (n+1))) := by
    refine contDiff_pi.mpr fun k => ?_
    cases k using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact contDiff_id
    | succ k => simp only [Fin.cons_succ]; exact contDiff_const
  exact ((hg.smooth (n+1) (Fin.cons (.inr (Matrix.single i j 1)) (.inl ∘ l))).contDiffAt
    ((UniqueCFT.isOpen_distinct_config _).mem_nhds hxy)).comp x h.contDiffAt

theorem entry_divergence (hg : G.IsConservedTraceless) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (j : Fin 3) :
    (∑ i : Fin 3, fderiv ℝ (entry G l y i j) x (Pi.single i 1)) = 0 := by
  have h := (hg (n+1) (Fin.cons (.inr 0) (.inl ∘ l)) (Fin.cons x y) hxy 0).2.2.2 j
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  exact h

theorem entry_expansion (hg : G.IsConservedTraceless) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (A : Tensor) :
    G (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y) =
      ∑ i, ∑ j, A i j * entry G l y i j x := by
  have h := (hg (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y) hxy 0).1
  simp only [Fin.cons_zero, Fin.update_cons_zero] at h
  let L : Tensor →ₗ[ℝ] ℝ := IsLinearMap.mk' _ h
  have he (i j : Fin 3) : Matrix.single i j (A i j) =
      A i j • (Matrix.single i j 1 : Tensor) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have ha := congrArg L (Matrix.matrix_eq_sum_single A)
  simp only [he, map_sum, map_smul, smul_eq_mul] at ha
  exact ha

/-- After symmetrization the full velocity gradient gives the strain contraction. -/
theorem gradient_expansion (hg : G.IsConservedTraceless) (l : Fin n → Fin 2)
    (hxy : Function.Injective (Fin.cons x y)) (v : Fin 3 → RealTest) :
    G (n+1) (Fin.cons (.inr (strain v x)) (.inl ∘ l)) (Fin.cons x y) =
      ∑ i, ∑ j, fderiv ℝ (v j) x (Pi.single i 1) * entry G l y i j x := by
  let D : Tensor := Matrix.of fun i j => fderiv ℝ (v j) x (Pi.single i 1)
  have hD : strain v x = Splitting.symmetricPart D := by
    ext i j
    simp only [strain, Splitting.symmetricPart, D, Matrix.of_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  rw [hD, Splitting.head_symmetric hg hxy]
  exact entry_expansion hg l hxy D

private theorem masked_entry_smooth (hg : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hm : ContDiff ℝ ∞ m)
    (hsep : ∀ x ∈ tsupport m, Function.Injective (Fin.cons x y)) (i j : Fin 3) :
    ContDiff ℝ ∞ (fun x => m x * entry G l y i j x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport m
  · exact hm.contDiffAt.mul (entry_smooth hg l (hsep x hx) i j)
  refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
  rw [hz, Pi.zero_apply, zero_mul]

private theorem masked_divergence (hg : G.IsConformal (fun _ => Δ))
    (l : Fin n → Fin 2) (hm : ContDiff ℝ ∞ m)
    (hsep : ∀ x ∈ tsupport m, Function.Injective (Fin.cons x y)) (j : Fin 3) (x : Point 2) :
    (∑ i : Fin 3, fderiv ℝ (fun z => m z * entry G l y i j z) x (Pi.single i 1)) =
      ∑ i : Fin 3, entry G l y i j x * fderiv ℝ m x (Pi.single i 1) := by
  by_cases hx : x ∈ tsupport m
  · have hd (i : Fin 3) := (entry_smooth hg l (hsep x hx) i j).differentiableAt (by simp)
    simp only [fderiv_fun_mul (hm.differentiable (by simp) x) (hd _), add_apply,
      smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      entry_divergence hg.stress l (hsep x hx), mul_zero, zero_add]
  · have ho (i : Fin 3) : x ∉ tsupport (fun z => m z * entry G l y i j z) :=
      fun h => hx (tsupport_mul_subset_left h)
    simp only [fderiv_of_notMem_tsupport ℝ (ho _), fderiv_of_notMem_tsupport ℝ hx,
      zero_apply, mul_zero]

/-- The signed flux through a smooth cutoff around the magnetic points. -/
def boundary (G : ScalarStressKernel 2 (Fin 2)) (l : Fin n → Fin 2)
    (v : Fin 3 → RealTest) (m : Point 2 → ℝ) (y : Config 2 n) : ℝ :=
  -(∫ x, ∑ j : Fin 3, (∑ i : Fin 3, entry G l y i j x *
    fderiv ℝ m x (Pi.single i 1)) * v j x)

/-- All derivatives of the separated stress kernel cancel, leaving only the
derivative of the cutoff. The sign is for the complement of the deleted balls. -/
theorem integrable_masked (hg : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hv : ∀ j, HasCompactSupport ⇑(v j)) (hm : ContDiff ℝ ∞ m)
    (hsep : ∀ x ∈ tsupport m, Function.Injective (Fin.cons x y)) :
    Integrable (fun x => m x * G (n+1) (Fin.cons (.inr (strain v x)) (.inl ∘ l)) (Fin.cons x y)) ∧
    (∫ x, m x * G (n+1) (Fin.cons (.inr (strain v x)) (.inl ∘ l)) (Fin.cons x y)) =
      boundary G l v m y := by
  let U (i j : Fin 3) (x : Point 2) := m x * entry G l y i j x
  have ht (i j : Fin 3) := transpose_integrable (F := U i j)
    (Pi.single i (1 : ℝ)) ((v j).smooth ⊤) (hv j)
    (fun _ _ => (masked_entry_smooth hg l hm hsep i j).contDiffAt)
  have he (x : Point 2) :
      m x * G (n+1) (Fin.cons (.inr (strain v x)) (.inl ∘ l)) (Fin.cons x y) =
        ∑ j, ∑ i, U i j x * fderiv ℝ (v j) x (Pi.single i 1) := by
    by_cases hx : x ∈ tsupport m
    · rw [gradient_expansion hg.stress l (hsep x hx), Finset.sum_comm]
      simp only [Finset.mul_sum, U]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp [U, image_eq_zero_of_notMem_tsupport hx]
  have hu (x : Point 2) (j : Fin 3) :
      (∑ i : Fin 3, entry G l y i j x * fderiv ℝ m x (Pi.single i 1)) * v j x =
        ∑ i, fderiv ℝ (U i j) x (Pi.single i 1) * v j x := by
    rw [← masked_divergence hg l hm hsep, Finset.sum_mul]
  simp only [boundary, he, hu]
  refine ⟨integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun i _ => (ht i j).1, ?_⟩
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => (ht i j).1),
    integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun i _ => (ht i j).2.1),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun i _ => (ht i j).1),
    integral_finsetSum _ (fun i _ => (ht i j).2.1), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => (ht i j).2.2

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
