module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Convolution

/-! The transpose of every ordered posterior coefficient gives the true ordinary test action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel

open Filter Finset Meet Meet.Posterior
open Path.Series (trim trim_eq trim_series composition_eq)
open scoped Topology

variable {E F : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : FormalMultilinearSeries ℝ E E} {L : FormalMultilinearSeries ℝ E (F →L[ℝ] F)}
    {u : F} {N : ℕ}

open FormalMultilinearSeries Substitution

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℤ → FormalMultilinearSeries ℝ X (E × F)}
    {A : FormalMultilinearSeries ℝ E (V →L[ℝ] V)}
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ X)

def variation (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) (i : ℤ) :=
  (ContinuousLinearMap.fst ℝ E F).compFormalMultilinearSeries (p i)

theorem response_comp (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F))
    (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) (i : ℤ) :
    response L p i = L.comp (variation p i) := by
  funext k
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [response,FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply]
  exact sum_congr rfl fun _ _ => rfl

/-- The ordinary test operator along the measured potential orbit. -/
def test (A : FormalMultilinearSeries ℝ E (V →L[ℝ] V))
    (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) (i : ℤ)
    (d : ι →₀ ℕ) : Module.End ℝ V :=
  (vector b (A.comp (variation p i)) d).toLinearMap

theorem test_zero (A : FormalMultilinearSeries ℝ E (V →L[ℝ] V))
    (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) (i : ℤ) (x : V) :
    test b A p i 0 x = A 0 0 x := by
  change vector b (A.comp (variation p i)) 0 x = _
  rw [vector_zero,comp_coeff_zero _ _ _ 0]

theorem test_constant {e : V} (h : ∀ n v, A (n+1) v e = 0)
    (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) (i : ℤ)
    (d : ι →₀ ℕ) (hd : d ≠ 0) : test b A p i d e = 0 := by
  have hh (n : ℕ) (hn : 0 < n) (v) : A n v e = 0 := by
    cases n with
    | zero => omega
    | succ n => exact h n v
  change vector b (A.comp (variation p i)) d e = _
  simp only [vector,FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply]
  refine sum_eq_zero fun _ _ => sum_eq_zero fun c _ => hh _ ?_ _
  exact c.length_pos_of_pos (Nat.pos_of_ne_zero ((Finsupp.degree_eq_zero_iff d).not.mpr hd))

theorem adjoint (J : F →L[ℝ] V →L[ℝ] ℝ) (h : ∀ n v d x, J (L n v d) x = J d (A n v x))
    (p : ℤ → FormalMultilinearSeries ℝ X (E × F)) (i : ℤ)
    (d : ι →₀ ℕ) (μ : F) (x : V) :
    J (vector b (response L p i) d μ) x = J μ (test b A p i d x) := by
  rw [response_comp]
  change _ = J μ (vector b (A.comp (variation p i)) d x)
  simp only [vector,FormalMultilinearSeries.comp,_root_.sum_apply,compAlongComposition_apply,
    map_sum,h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
