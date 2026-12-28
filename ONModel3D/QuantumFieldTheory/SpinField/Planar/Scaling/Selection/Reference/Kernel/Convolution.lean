module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel.Jet

/-! Read the signed posterior equation as a convolution on ordinary dual coefficients. -/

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

variable {p : ℤ → FormalMultilinearSeries ℝ X (E × F)}

open FormalMultilinearSeries

open Substitution

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ X)

theorem vector_augmented (q : FormalMultilinearSeries ℝ X F) (u : F) (d : ι →₀ ℕ) :
    vector b (constFormalMultilinearSeries ℝ X u + q) d = augmented b q u d := by
  rw [augmented]
  by_cases h : d = 0
  · rw [h,ite_eq_left rfl,vector_zero,vector_zero]
    rfl
  have hd := (Finsupp.degree_eq_zero_iff d).not.mpr h
  rw [ite_eq_right h,zero_add]
  apply vector_congr
  rw [FormalMultilinearSeries.add_apply,constFormalMultilinearSeries_apply_of_ne_zero hd,zero_add]

theorem resolved_series (L : FormalMultilinearSeries ℝ E (F →L[ℝ] F))
    (hz : ∀ i, p i 0 = 0) (i : ℤ) (N : ℕ) (u : F) :
    HasFPowerSeriesAt
      (fun x => (trim L N).sum ((trim (Orbit.pair p i) N).sum x).1.1
        (u + ((trim (Orbit.pair p i) N).sum x).2.2))
      ((product (trim L N) u).comp (trim (Orbit.pair p i) N)) 0 := by
  have ht := product_series (through L N) u
  rw [← at_zero hz i N] at ht
  exact ht.comp (trim_series _ _)

/-- The coefficient identity is obtained from a different finite
polynomial at every degree. It holds for any detector basis and any
ordinary linear test, regardless of the dimension of the signed space. -/
theorem convolution (h : Orbit.Solves (left T L u) (right L) (update T L u) p)
    (h₀ : baseline L u = u) (hz : ∀ i, p i 0 = 0)
    (i : ℤ) (J : F →L[ℝ] ℝ) (d : ι →₀ ℕ) :
    J (augmented b (functional p i) u d) =
      ∑ a ∈ antidiagonal d, J (vector b (response L p i) a.1
        (augmented b (functional p (i+1)) u a.2)) := by
  let N := d.degree
  have hh := action b (functional p (i+1)) u (potential_series L hz i N)
    (resolved_series L hz i N u) (fun x => by rw [future_eval]) J (d := d) le_rfl
  have he : (product (trim L N) u).comp (trim (Orbit.pair p i) N) d.degree =
      (constFormalMultilinearSeries ℝ X u + functional p i) d.degree := by
    unfold functional
    rw [← resolve h h₀ hz i]
    exact composition_eq (fun _ h => trim_product _ _ h) (fun _ h => trim_eq h)
  rw [vector_congr b _ he,vector_augmented] at hh
  refine hh.trans (sum_congr rfl fun a ha => ?_)
  have ha' : a.1.degree ≤ N :=
    Finsupp.degree_mono (le_self_add.trans_eq (mem_antidiagonal.mp ha))
  rw [vector_congr b _ (response_eq L p i ha')]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Kernel
end
