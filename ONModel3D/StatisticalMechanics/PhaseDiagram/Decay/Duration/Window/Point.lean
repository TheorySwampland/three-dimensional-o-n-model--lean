module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Density

/-! The pointwise input to the estimate on non-touching cells. For a fixed number of marks
it follows from the direction estimate `Circle.word_density`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner)

variable {n : ℕ} {m : Fin N} {L : ℝ}

/-- Pointwise estimate in the box, with the constant kept separate from the edge factors. -/
def PointBound (h : Threshold.BoundaryState β ν) (i j : Fin N) (L : ℝ) (H : ℕ → ℝ) : Prop :=
  ∀ n, 0 < H n ∧ ∀ (p : Fin n → Space), Circle.Apart p →
    (∀ k l, ‖p k - p l‖ ≤ L) → ∀ σ : Equiv.Perm (Fin n), (∀ v, σ v ≠ v) →
      ∀ᶠ R : ℕ in atTop, density h i j R (fun v => corner R (p v)) σ ≤
        H n * ∏ v, ‖p v - p (σ v)‖⁻¹

theorem density_empty (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (R : ℕ)
    (x : Fin 0 → Site) (σ : Equiv.Perm (Fin 0)) : density h i j R x σ = 1 := by
  simp only [density, load_empty h hij, pow_zero, div_one, limsup_const]

theorem density_edge (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    {f : Fin n → Fin N → ℝ} (hf : ∀ l, ∑ a ∈ univ.erase i, f l a ^ 2 ≤ 1)
    (R : ℕ) (x : Fin n → Site) (σ : Equiv.Perm (Fin n)) (p : Fin n → Space) :
    (∏ v, edge i f p v (σ v)) * density h i j R x σ ≤
      2 ^ n * Circle.word i j ν R f x univ univ * ∏ v, ‖p v - p (σ v)‖⁻¹ := by
  simp only [edge, prod_mul_distrib]
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (density_le h hij hf R x σ)
    (prod_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _))

theorem point_bound (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i) (hjm : j ≠ m)
    (hL : Low i j ν) (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν) (hbox : 1 ≤ L) :
    ∃ H, PointBound h i j L H := by
  have hn (n : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ p : Fin n → Space, Circle.Apart p →
      (∀ k l, ‖p k - p l‖ ≤ L) → ∀ σ : Equiv.Perm (Fin n), (∀ v, σ v ≠ v) →
      ∀ᶠ R : ℕ in atTop, density h i j R (fun v => corner R (p v)) σ ≤
        K * ∏ v, ‖p v - p (σ v)‖⁻¹ := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact ⟨1, one_pos, fun _ _ _ _ _ => .of_forall fun R => by simp [density_empty h hij]⟩
    obtain ⟨c, K, hc, hK, ht⟩ := word_density h hij hm hjm hL hP hα n hpos hbox
    refine ⟨2 ^ n * K / c ^ n, by positivity, fun p hp hd σ hσ => ?_⟩
    obtain ⟨f, hf, he, hw⟩ := ht p hp hd
    have hp' : c ^ n ≤ ∏ v, edge i f p v (σ v) := by
      refine le_trans (b := ∏ _v : Fin n, c) (by simp) ?_
      exact prod_le_prod₀ (fun _ _ => hc.le) fun v _ => he _ _ (hσ v).symm
    filter_upwards [hw] with R hR
    rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hc n)]
    exact (mul_le_mul_of_nonneg_right hp' (density_nonneg h hij R _ σ)).trans
      ((density_edge h hij (fun l => (hf l).le) R _ σ p).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity))
          (prod_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _))))
  choose H hH using hn
  exact ⟨H, hH⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
