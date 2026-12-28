module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Pair

/-!
# Projecting away monomials of odd color multiplicity
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open StatisticalMechanics.PhaseDiagram (rotateConfig)
open Critical.AxialComparison (bySign)

def reflect (j : Fin 2) : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 2 => bySign (decide (i ≠ j))

theorem reflect_apply (j : Fin 2) (v : SpinSpace 2) (i : Fin 2) :
    reflect j v i = if i = j then -v i else v i := by
  change bySign (decide (i ≠ j)) _ = _
  by_cases h : i = j <;> simp [h, bySign] <;> rfl

theorem reflect_sign (j : Fin 2) : reflect j ∈ Parity.signs := by
  refine ⟨fun i : Fin 2 => decide (i = j), ?_⟩
  change ∀ (v : SpinSpace 2) (i : Fin 2), reflect j v i = if decide (i = j) then -v i else v i
  intro v i
  simp only [reflect_apply, decide_eq_true_eq]

def average (j : Fin 2) (X : Observable) : Observable :=
  (1/2:ℝ) • (X + X ∘ rotateConfig (reflect j))

def project (X : Observable) := (1/2:ℝ) • skew (average 1 (average 0 X))

theorem average_fixed (j : Fin 2) (h : Test r X (.axial 0)) : average j X = X := by
  funext ω
  have hf := h.invariant _ (reflect_sign j) ω (rotateConfig (reflect j) ω) (fun _ => rfl)
  simp only [average, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply, hf]
  ring

theorem project_fixed (h : Test r X (.axial 0)) : project X = X := by
  rw [project, average_fixed _ h, average_fixed _ h]
  funext ω
  change (1/2:ℝ) * (X ω - X (ω ∘ M)) = _
  rw [h.odd]
  ring

theorem average_smul (j : Fin 2) (a : ℝ) (X : Observable) :
    average j (a • X) = a • average j X := by
  funext ω
  simp only [average, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply]
  ring

theorem project_smul (a : ℝ) (X : Observable) : project (a • X) = a • project X := by
  rw [project, project, average_smul, average_smul, skew, skew, flip_smul, ← smul_sub, smul_comm]

theorem average_sum {ι : Type*} (s : Finset ι) (j : Fin 2) (f : ι → Observable) :
    average j (∑ i ∈ s, f i) = ∑ i ∈ s, average j (f i) := by
  funext ω
  simp only [average, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Function.comp_apply,
    Finset.sum_apply, ← Finset.mul_sum, Finset.sum_add_distrib]

theorem project_sum {ι : Type*} (s : Finset ι) (f : ι → Observable) :
    project (∑ i ∈ s, f i) = ∑ i ∈ s, project (f i) := by
  simp only [project, average_sum, skew, flip_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]

theorem field_reflect (j i : Fin 2) (r : ℕ) (w : Site → ℝ) (ω : SpinConfiguration 2) :
    Signal.field (box r) w i (rotateConfig (reflect j) ω) =
      (if i = j then (-1:ℝ) else 1) * Signal.field (box r) w i ω := by
  rw [Signal.field, Signal.field, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change w x * (reflect j (ω x).val i) = _
  rw [reflect_apply]
  split <;> ring

theorem word_reflect (j : Fin 2) (r : ℕ) (i : Fin m → Fin 2) (w : Fin m → Site → ℝ)
    (ω : SpinConfiguration 2) :
    word r i w (rotateConfig (reflect j) ω) =
      (-1:ℝ) ^ count i j * word r i w ω := by
  simp only [word, Finset.prod_apply, field_reflect, Finset.prod_mul_distrib]
  have hp := prod_colors i (fun k => if k = j then (-1:ℝ) else 1)
  rw [hp]
  fin_cases j <;> simp

theorem average_word (j : Fin 2) (r : ℕ) (i : Fin m → Fin 2) (w : Fin m → Site → ℝ) :
    average j (word r i w) =
      if _root_.Even (count i j) then word r i w else 0 := by
  funext ω
  simp only [average, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
    Function.comp_apply, word_reflect]
  by_cases h : _root_.Even (count i j)
  · rw [ite_eq_left h, h.neg_one_pow]
    ring
  · rw [ite_eq_right h, (Nat.not_even_iff_odd.mp h).neg_one_pow, Pi.zero_apply]
    ring

theorem project_word (r : ℕ) (i : Fin m → Fin 2) (w : Fin m → Site → ℝ) :
    project (word r i w) = 0 ∨
    ∃ a b : ℕ, count i 0 = 2*a ∧ count i 1 = 2*b ∧
      project (word r i w) = (1/2:ℝ) • skew (word r i w) := by
  by_cases h₀ : _root_.Even (count i 0)
  · by_cases h₁ : _root_.Even (count i 1)
    · obtain ⟨a, ha⟩ := h₀
      obtain ⟨b, hb⟩ := h₁
      right
      refine ⟨a,b, by omega, by omega, ?_⟩
      rw [project, average_word, ite_eq_left (show _root_.Even (count i 0) from ⟨a,ha⟩),
        average_word, ite_eq_left (show _root_.Even (count i 1) from ⟨b,hb⟩)]
    · left
      rw [project, average_word, ite_eq_left h₀, average_word, ite_eq_right h₁]
      funext ω
      simp [skew, flip]
  · left
    rw [project, average_word, ite_eq_right h₀]
    funext ω
    simp [average, skew, flip]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
