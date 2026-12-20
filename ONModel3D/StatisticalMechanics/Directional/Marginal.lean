module

public import ONModel3D.StatisticalMechanics.Directional.Average
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Finite product averages. Integrating unused labels leaves the average
unchanged, as needed to treat an arbitrary subset of pinned sites in
ising-ii/random.md, lines 53–58 and 110. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {I A : Type} [DecidableEq I] [Fintype A] {U B : Finset I}
    {p : I → A → ℝ} {F H : (I → A) → ℝ}

theorem avg_const (hp : ∀ i, ∑ a, p i a = 1) (U : Finset I) (z : I → A) (r : ℝ) :
    avg p U z (fun _ => r) = r := by
  rw [avg,← Finset.sum_mul,← Fintype.prod_sum]
  simp only [hp,Finset.prod_const_one,one_mul]

theorem avg_sum {κ : Type*} (p : I → A → ℝ) (U : Finset I) (z : I → A)
    (s : Finset κ) (f : κ → (I → A) → ℝ) :
    avg p U z (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, avg p U z (f i) := by
  simp only [avg,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem avg_scale (p : I → A → ℝ) (U : Finset I) (z : I → A)
    (d : ℝ) (F : (I → A) → ℝ) :
    avg p U z (fun v => d * F v) = d * avg p U z F := by
  rw [avg,avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem avg_mono (hp : ∀ i a, 0 ≤ p i a) (U : Finset I) (z : I → A)
    (h : ∀ v, F v ≤ H v) : avg p U z F ≤ avg p U z H :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _)
    (Finset.prod_nonneg fun _ _ => hp _ _)

theorem avg_extend (p : I → A → ℝ) (z z' : I → A)
    (h : DependsOn F (U : Set I)) : avg p U z F = avg p U z' F := by
  apply Finset.sum_congr rfl
  intro v _
  exact congrArg (_ * ·) (h fun i hi => by simp only [fill,dite_eq_left (show i ∈ U from hi)])

theorem avg_subset (hp : ∀ i, ∑ a, p i a = 1) (hu : U ⊆ B)
    (z : I → A) (h : DependsOn F (U : Set I)) : avg p B z F = avg p U z F := by
  induction B using Finset.strongInductionOn generalizing z with
  | _ B ih =>
    rcases hu.eq_or_ssubset with h' | h'
    · rw [h']
    obtain ⟨i,hi,ho⟩ := Finset.exists_of_ssubset h'
    have he := Finset.subset_erase.mpr ⟨hu,ho⟩
    have eq (a) : avg p (B.erase i) (Function.update z i a) F = avg p U z F :=
      (ih _ (Finset.erase_ssubset hi) he _).trans (avg_extend p _ _ h)
    rw [avg_erase p hi]
    simp only [eq,← Finset.sum_mul,hp,one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
