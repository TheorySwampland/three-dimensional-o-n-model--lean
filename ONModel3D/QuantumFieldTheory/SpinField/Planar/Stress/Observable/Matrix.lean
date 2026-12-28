module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Wall
import Mathlib.Tactic.FinCases

/-!
# A single matrix density on the wall

Choose representatives for the independent entries of the fixed cubic
component. The remaining entries are determined pointwise by symmetry
and the zero-trace condition. All scalar probes and all nine entries are
then represented on the same free cube and the same outer layer.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Construction (freeCube HasDualBound)

/-- A bounded matrix-valued wall density representing the signed functional.
All its entries are local internal scalars. -/
structure IsWallDensity (c : Part) (L : Observable → Tensor) (n : ℕ)
    (d : SpinConfiguration 2 → Tensor) : Prop where
  scalar : ∀ i j, IsScalarProbe (fun σ => d σ i j)
  support : DependsOn d (predictionWall n)
  symmetric : ∀ σ, (d σ).IsSymm
  component : ∀ σ, tracelessComponent (d σ) c = d σ
  represents : ∀ X, IsScalarProbe X → DependsOn X (box n : Set Site) →
    ∀ i j, L X i j = ∫ σ, d σ i j * X σ ∂(freeCube n).toMeasure

theorem IsWallDensity.traceless {c : Part} {L : Observable → Tensor} {n : ℕ}
    {d : SpinConfiguration 2 → Tensor} (hd : IsWallDensity c L n d) (σ : SpinConfiguration 2) :
    (d σ).trace = 0 := by
  rw [← hd.component σ, tracelessComponent_trace]

namespace WallDensity

private def complete : Part → Tensor → Tensor
  | .diagonal, T => !![T 0 0, 0, 0; 0, T 1 1, 0; 0, 0, -(T 0 0 + T 1 1)]
  | .shear, T => !![0, T 0 1, T 0 2; T 0 1, 0, T 1 2; T 0 2, T 1 2, 0]

private theorem complete_symm (c : Part) (T : Tensor) : (complete c T).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  cases c <;> fin_cases i <;> fin_cases j <;> rfl

private theorem complete_component (c : Part) (T : Tensor) :
    tracelessComponent (complete c T) c = complete c T := by
  have h (p : Part) : (complete p T).trace = 0 := by
    cases p <;> simp [Matrix.trace_fin_three, complete]
  cases c <;> simp only [tracelessComponent, h, zero_div, zero_smul, sub_zero]
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [component, complete]

private theorem complete_eq {c : Part} {T : Tensor} (hs : T.IsSymm)
    (hc : tracelessComponent T c = T) : complete c T = T := by
  have ht := tracelessComponent_trace T c
  rw [hc, Matrix.trace_fin_three] at ht
  have hz : T 2 2 = -(T 0 0 + T 1 1) := eq_neg_of_add_eq_zero_right ht
  ext i j
  have hij := congrFun (congrFun hc i) j
  cases c <;> fin_cases i <;> fin_cases j <;>
    simp [complete, hz, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2] <;>
    simpa [tracelessComponent, component, hz, Matrix.trace_fin_three,
      hs.apply 0 1, hs.apply 0 2, hs.apply 1 2] using hij

private theorem complete_entry (c : Part) (i j : Fin 3) (P : (Tensor → ℝ) → Prop)
    (he : ∀ a b, P (fun T => T a b)) (h0 : P (fun _ => 0))
    (ht : P (fun T => -(T 0 0 + T 1 1))) :
    P (fun T => complete c T i j) := by
  cases c <;> fin_cases i <;> fin_cases j <;>
    first | exact h0 | exact ht | exact he 0 0 | exact he 1 1 | exact he 0 1 |
      exact he 0 2 | exact he 1 2

private theorem assemble {c : Part} {L : Observable → Tensor} {n : ℕ} {R : ℝ}
    {U : Observable} (h : IsTensorDual c U L) (hR : 0 ≤ R)
    (M : SpinConfiguration 2 → Tensor) (hs : ∀ i j, IsScalarProbe (fun σ => M σ i j))
    (hd : DependsOn M (predictionWall n)) (hb : ∀ σ i j, |M σ i j| ≤ R)
    (he : ∀ X, IsScalarProbe X → DependsOn X (box n : Set Site) →
      ∀ i j, L X i j = ∫ σ, M σ i j * X σ ∂(freeCube n).toMeasure) :
    IsWallDensity c L n (fun σ => complete c (M σ)) ∧
      ∀ σ i j, |complete c (M σ) i j| ≤ 2 * R := by
  refine ⟨⟨?_, ?_, fun σ => complete_symm _ _, fun σ => complete_component _ _, ?_⟩, ?_⟩
  · intro i j
    apply complete_entry c i j (fun f => IsScalarProbe (fun σ => f (M σ))) hs .zero
    simpa only [neg_one_smul] using! ((hs 0 0).add (hs 1 1)).smul (-1)
  · intro σ τ hστ
    exact congrArg (complete c) (hd hστ)
  · intro X hX hx i j
    rw [← complete_eq (h.symmetric hX) (h.component hX)]
    apply complete_entry c i j
      (fun f => f (L X) = ∫ σ, f (M σ) * X σ ∂(freeCube n).toMeasure) (he X hX hx)
    · simp
    · have hi (a b) := ((hs a b).bounded.mul hX.bounded).integrable (freeCube n)
      simp only [neg_mul, add_mul, integral_neg, integral_add (hi 0 0) (hi 1 1), he X hX hx]
  · intro σ i j
    apply complete_entry c i j (fun f => |f (M σ)| ≤ 2 * R)
    · exact fun a b => (hb σ a b).trans (le_mul_of_one_le_left hR one_le_two)
    · rw [abs_zero]
      positivity
    · rw [abs_neg, two_mul]
      exact (abs_add_le _ _).trans (add_le_add (hb σ 0 0) (hb σ 1 1))

end WallDensity

/-- One symmetric traceless density on the actual wall of the free cube
realizes all entries, with the sharp measured scale in the bound. -/
theorem Calibrated.exists_wall_density {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ B : ℝ} {z : Spacing → Spacing} {D : Calibration} {c : Part}
    (h : Calibrated ν Δ B z D) (hν : IsFreeBoundaryState betaChi ν)
    (hb : HasDualBound (Admissible c) (D.coefficient c) (D.factor c)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∃ d : SpinConfiguration 2 → Tensor,
      IsWallDensity c (dualTensor D c) n d ∧
        ∀ σ i j, |d σ i j| ≤ C * (n : ℝ) ^ 3 / D.factor c n := by
  choose K hK hh using h.entry_wall_density hν hb
  let C := ∑ i, ∑ j, K i j
  have hle (i j) : K i j ≤ C :=
    (Finset.single_le_sum (f := K i) (fun a _ => (hK i a).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, K a b)
        (fun a _ => Finset.sum_nonneg fun b _ => (hK a b).le) (Finset.mem_univ i))
  have hC := (hK 0 0).trans_le (hle 0 0)
  have hp : ∀ n, 0 < D.factor c n := by
    obtain ⟨_, _, hc⟩ := h
    exact (hc c).1
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hh i)] with n hn
  choose d hs hw hbound he using hn
  let M (σ : SpinConfiguration 2) : Tensor := Matrix.of fun i j => d i j σ
  have hdep : DependsOn M (predictionWall n) := by
    intro σ τ e
    ext i j
    exact hw i j e
  have hw' := hp n
  have hb' (σ i j) : |M σ i j| ≤ C * (n : ℝ) ^ 3 / D.factor c n :=
    (hbound i j σ).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hle i j) (by positivity)) hw'.le)
  obtain ⟨hrep, hnorm⟩ := WallDensity.assemble (h.isTensorDual hν c)
    (by positivity : 0 ≤ C * (n : ℝ) ^ 3 / D.factor c n) M hs hdep hb'
    (fun X hX hx i j => he i j X hX hx)
  exact ⟨_, hrep, fun σ i j => (hnorm σ i j).trans_eq (by ring)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
