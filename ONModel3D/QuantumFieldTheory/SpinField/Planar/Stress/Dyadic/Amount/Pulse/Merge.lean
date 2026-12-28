module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition

/-!
# Merging independent noisy readings at repeated sites
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse


open MeasureTheory Matrix Displacement.Report.Gaussian

namespace Merge

variable {K : Type} [Fintype K] (A : K → Site) (b : K → ℝ)
    (D : Finset Site) (d : ↥D → ℝ) (hA : ∀ k, A k ∈ D)

/-- Each source coordinate maps to copies of a single site and color. -/
def target (u : K × Fin 2) : ↥D × Fin 2 := (⟨A u.1,hA u.1⟩,u.2)

def spread : Matrix (K × Fin 2) (↥D × Fin 2) ℝ :=
  fun u i => if target A D hA u = i then b u.1 / d i.1 else 0

omit [Fintype K] in
theorem match_iff (u : K × Fin 2) (i : ↥D × Fin 2) :
    target A D hA u = i ↔ A u.1 = i.1.val ∧ u.2 = i.2 :=
  by simp [target,Prod.ext_iff,Subtype.ext_iff]

omit [Fintype K] in
theorem fiber (k : K) (i : ↥D × Fin 2) :
    (∑ j : Fin 2, spread A b D d hA (k,j) i * spread A b D d hA (k,j) i) =
      if A k = i.1.val then (b k)^2 / (d i.1)^2 else 0 := by
  rw [Finset.sum_eq_single i.2]
  · by_cases he : A k = i.1.val
    · simp [spread,match_iff,he,← sq,div_pow]
    · simp [spread,match_iff,he]
  · intro j _ hj
    simp [spread,match_iff,hj]
  · simp

theorem gram (hd : ∀ i, 0 < d i)
    (he : ∀ i, d i ^ 2 = ∑ k ∈ Finset.univ.filter (fun k => A k = i.val), b k ^ 2) :
    (spread A b D d hA)ᵀ * spread A b D d hA = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Fintype.sum_prod_type]
    simp only [Matrix.transpose_apply, fiber]
    rw [← Finset.sum_filter, ← Finset.sum_div, ← he i.1, div_self (sq_pos_of_pos (hd i.1)).ne']
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : target A D hA u = i
    · simp [spread,hu,hij]
    · simp [spread,hu]

omit [Fintype K] in
theorem apply_signal (hd : ∀ i, 0 < d i) (x : Site → Fin 2 → ℝ) :
    spread A b D d hA *ᵥ (fun i => d i.1 * x i.1.val i.2) =
      (fun u => b u.1 * x (A u.1) u.2) := by
  funext u
  simp only [mulVec,dotProduct,spread,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true]
  rw [← mul_assoc,div_mul_cancel₀ _ (hd _).ne']
  rfl

end Merge

/-- Expand a report with one row per site to the repeated rows.
The added noise lies in the orthogonal complement of the signal
and can be removed deterministically, for every noise realization. -/
theorem merge {K : Type} [Fintype K] (A : K → Site) (b : K → ℝ)
    (D : Finset Site) (d : ↥D → ℝ) (hA : ∀ k, A k ∈ D)
    (hd : ∀ i, 0 < d i)
    (he : ∀ i, d i ^ 2 = ∑ k ∈ Finset.univ.filter (fun k => A k = i.val), b k ^ 2) :
    ∃ (f : (↥D × Fin 2 → ℝ) × (K × Fin 2 → ℝ) → K × Fin 2 → ℝ)
      (g : (K × Fin 2 → ℝ) → ↥D × Fin 2 → ℝ),
      MeasurePreserving f ((Grid.noise ↥D).prod (Grid.noise K)) (Grid.noise K) ∧
      Measurable g ∧ (∀ p, g (f p) = p.1) ∧
      ∀ (x : Site → Fin 2 → ℝ) (p : (↥D × Fin 2 → ℝ) × (K × Fin 2 → ℝ)),
        f ((fun i => d i.1 * x i.1.val i.2) + p.1,p.2) =
          (fun i => b i.1 * x (A i.1) i.2) + f p := by
  classical
  let R := Merge.spread A b D d hA
  have hR : Rᵀ * R = 1 := Merge.gram A b D d hA hd he
  let F : Frame (K × Fin 2) (↥D × Fin 2) :=
    ⟨R, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul]⟩
  have hF : Rᵀ * F.rest = 0 := by
    change Rᵀ * (1 - R * Rᵀ) = 0
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hR, Matrix.one_mul, sub_self]
  refine ⟨fuse R F.rest, fun y => Rᵀ *ᵥ y, fuse_preserving R F.rest F.law_map,
    measurable_matrix Rᵀ, ?_, ?_⟩
  · intro p
    simp only [fuse,mulVec_add,mulVec_mulVec,hR,one_mulVec,hF,zero_mulVec,add_zero]
  · intro x p
    have hu : R *ᵥ (fun i => d i.1 * x i.1.val i.2) =
        fun i => b i.1 * x (A i.1) i.2 := Merge.apply_signal A b D d hA hd x
    simp only [fuse,mulVec_add,hu,add_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
