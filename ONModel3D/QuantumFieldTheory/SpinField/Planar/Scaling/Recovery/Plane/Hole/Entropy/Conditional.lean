module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region

/-! Finite conditional probabilities, with a uniform law at null records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy

open Finset MeasureTheory UniqueCFT.Entropy Scaling.Equator.Loop.Time.Light.Wave
open scoped BigOperators Classical

variable {α : Type*} {Y Z D A : Finset α}

def conditional (μ : ProbabilityMeasure (α → Bool)) (z : Pattern Z) (y : Pattern Y) : ℝ :=
  if weight μ z = 0 then (Fintype.card (Pattern Y) : ℝ)⁻¹
  else μ.toMeasure.real (cylinder y ∩ cylinder z) / weight μ z

theorem conditional_nonneg (μ : ProbabilityMeasure (α → Bool)) (z : Pattern Z) (y : Pattern Y) :
    0 ≤ conditional μ z y := by
  unfold conditional
  split
  · positivity
  · exact div_nonneg measureReal_nonneg (weight_nonneg μ z)

theorem sum_conditional (μ : ProbabilityMeasure (α → Bool)) (z : Pattern Z) (Y : Finset α) :
    ∑ y : Pattern Y, conditional μ z y = 1 := by
  by_cases h : weight μ z = 0
  · have hcard : (Fintype.card (Pattern Y) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [conditional, ite_eq_left h, sum_const, card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard]
  · simp only [conditional, ite_eq_right h, ← sum_div]
    have he : (∑ y : Pattern Y, μ.toMeasure.real (cylinder y ∩ cylinder z)) = weight μ z := by
      calc
        _ = ∑ y : Pattern Y, μ.toMeasure.real (cylinder z ∩ cylinder y) :=
          sum_congr rfl fun _ _ => congrArg μ.toMeasure.real (Set.inter_comm _ _)
        _ = _ := sum_inter_cylinder μ Y (measurableSet_cylinder z)
    rw [he, div_self h]


def factor (μ : ProbabilityMeasure (α → Bool)) (hy : Y ⊆ D) (hz : Z ⊆ D)
    (p : Pattern D) : ℝ :=
  conditional μ (restrictBits hz p) (restrictBits hy p)

theorem factor_nonneg (μ : ProbabilityMeasure (α → Bool)) (hy : Y ⊆ D) (hz : Z ⊆ D)
    (p : Pattern D) : 0 ≤ factor μ hy hz p :=
  conditional_nonneg μ _ _

theorem cylinder_restrict (h : A ⊆ D) (p : Pattern D) :
    cylinder p ⊆ cylinder (restrictBits h p) := by
  intro ω hp
  exact congrArg (restrictBits h) hp

theorem weight_restrict_le (μ : ProbabilityMeasure (α → Bool)) (h : A ⊆ D) (p : Pattern D) :
    weight μ p ≤ weight μ (restrictBits h p) :=
  measureReal_mono (cylinder_restrict h p)

theorem factor_pos (μ : ProbabilityMeasure (α → Bool)) (hy : Y ⊆ D) (hz : Z ⊆ D)
    {p : Pattern D} (hp : 0 < weight μ p) : 0 < factor μ hy hz p := by
  have h : cylinder p ⊆ cylinder (restrictBits hy p) ∩ cylinder (restrictBits hz p) :=
    Set.subset_inter (cylinder_restrict hy p) (cylinder_restrict hz p)
  have hm : weight μ p ≤ μ.toMeasure.real
      (cylinder (restrictBits hy p) ∩ cylinder (restrictBits hz p)) :=
    measureReal_mono h
  have hz' := hp.trans_le (weight_restrict_le μ hz p)
  rw [factor, conditional, ite_eq_right hz'.ne']
  exact div_pos (hp.trans_le hm) hz'

variable [DecidableEq α]

theorem cylinder_union (hy : Y ⊆ D) (hz : Z ⊆ D) (p : Pattern D) :
    cylinder (restrictBits (union_subset hy hz) p) =
      cylinder (restrictBits hy p) ∩ cylinder (restrictBits hz p) := by
  ext ω
  constructor
  · intro h
    exact ⟨cylinder_restrict subset_union_left _ h, cylinder_restrict subset_union_right _ h⟩
  · rintro ⟨hy',hz'⟩
    funext i
    rcases mem_union.mp i.property with h | h
    · exact congrFun hy' ⟨i,h⟩
    · exact congrFun hz' ⟨i,h⟩

theorem factor_eq_div (μ : ProbabilityMeasure (α → Bool)) (hy : Y ⊆ D) (hz : Z ⊆ D)
    (p : Pattern D) (hp : weight μ (restrictBits hz p) ≠ 0) :
    factor μ hy hz p =
      weight μ (restrictBits (union_subset hy hz) p) / weight μ (restrictBits hz p) := by
  rw [factor, conditional, ite_eq_right hp, ← cylinder_union hy hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Entropy
end
