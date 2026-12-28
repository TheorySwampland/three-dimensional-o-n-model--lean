module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition.Continuum

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology ContDiff

/-! The face weights and the point-split pairing are linear in the test tensor,
including at coinciding configurations. -/

theorem weight_add (A D : Tensor) (k : Fin 3) (s : Bool) :
    weight (A + D) k s = weight A k s + weight D k s := by
  simp only [weight, Matrix.trace_add, Matrix.add_apply]
  ring

theorem weight_smul (c : ℝ) (A : Tensor) (k : Fin 3) (s : Bool) :
    weight (c • A) k s = c * weight A k s := by
  simp only [weight, Matrix.trace_smul, Matrix.smul_apply, smul_eq_mul]
  ring

@[simp] theorem weight_zero (k : Fin 3) (s : Bool) : weight 0 k s = 0 := by
  simp [weight]

@[simp] theorem weight_one (k : Fin 3) (s : Bool) : weight 1 k s = 0 := by
  have hn : (axes k).1 ≠ (axes k).2 := by fin_cases k <;> decide
  norm_num [weight, Matrix.trace_one, Matrix.one_apply_ne hn]

variable (G : ScalarStressKernel 2 (Fin 2)) (Δ B h : ℝ) {n : ℕ}

theorem splitStress_add (A D : Tensor) (x : Point 2) (l : Fin n → Fin 2 ⊕ Tensor)
    (y : Config 2 n) :
    splitStress G Δ B h (A + D) x l y =
      splitStress G Δ B h A x l y + splitStress G Δ B h D x l y := by
  simp only [splitStress, weight_add, add_mul, Finset.sum_add_distrib, mul_add]

theorem splitStress_smul (c : ℝ) (A : Tensor) (x : Point 2) (l : Fin n → Fin 2 ⊕ Tensor)
    (y : Config 2 n) :
    splitStress G Δ B h (c • A) x l y = c * splitStress G Δ B h A x l y := by
  simp only [splitStress, weight_smul, mul_assoc, ← Finset.mul_sum]
  ring

@[simp] theorem splitStress_zero (x : Point 2) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) :
    splitStress G Δ B h 0 x l y = 0 := by
  simp [splitStress]

@[simp] theorem splitStress_one (x : Point 2) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) :
    splitStress G Δ B h 1 x l y = 0 := by
  simp [splitStress]

/-- For fixed spectator labels and positions, the split response is a linear form. -/
def splitLinear (x : Point 2) (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) :
    Tensor →ₗ[ℝ] ℝ where
  toFun A := splitStress G Δ B h A x l y
  map_add' A D := splitStress_add G Δ B h A D x l y
  map_smul' c A := splitStress_smul G Δ B h c A x l y

variable {A D : Point 2 → Tensor}

theorem IsWindow.add (hA : IsWindow A) (hD : IsWindow D) : IsWindow (A + D) :=
  ⟨hA.1.add hD.1, fun x => (hA.2.1 x).add (hD.2.1 x),
    fun i j => (hA.2.2 i j).add (hD.2.2 i j)⟩

theorem IsWindow.smul (hA : IsWindow A) (c : ℝ) : IsWindow (c • A) :=
  ⟨hA.1.comp_left (g := fun Y => c • Y) (smul_zero _), fun x => (hA.2.1 x).smul c,
    fun i j => contDiff_const.mul (hA.2.2 i j)⟩

theorem IsWindow.of_scalar {g : RealTest} (hg : HasCompactSupport ⇑g) :
    IsWindow (fun x => g x • (1 : Tensor)) :=
  ⟨hg.comp_left (g := fun t => t • (1 : Tensor)) (zero_smul _ _),
    fun x => Matrix.isSymm_one.smul (g x), fun _ _ => (g.smooth ⊤).mul contDiff_const⟩

theorem IsWindow.continuous_entry (hA : IsWindow A) (i j : Fin 3) :
    Continuous (fun x => A x i j) :=
  (hA.2.2 i j).continuous

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
