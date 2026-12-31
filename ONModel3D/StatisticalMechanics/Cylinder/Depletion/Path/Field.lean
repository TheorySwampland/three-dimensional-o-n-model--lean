module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path.Coefficient
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path.Relation
import ONModel3D.StatisticalMechanics.Stiffness.Mark.PathLinear

/-! The test at the end of the first path can only increase if evaluated
after the further paths in a coefficient of the field partition function.
Apply the comparison to each coefficient before summing the field series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path

open MeasureTheory FixedCenter.Large

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}
  {F f : (I → ℝ) → ℝ}

private theorem push (hA : ∀ i j, 0 ≤ A i j) (hc : ∀ i, 0 ≤ c i)
    (hf : Continuous f) (h₀ : ∀ y, 0 ≤ f y)
    (hF : Continuous F) (hanti : AntitoneOn F (Set.Icc 0 1)) (i : I)
    (x : I → ℝ) (hx : x ∈ Set.Icc 0 1) :
    Wick.path A (fun k y => c k * f y) i x * F x ≤
      Wick.path A (fun k y => c k * (f y * F y)) i x := by
  have hs (k : I) : Continuous fun y => c k * f y := continuous_const.mul hf
  rw [mul_comm, ← Stiffness.Mark.path_const_mul (F x) hs]
  refine Sign.path_mono hA (fun k => continuous_const.mul (hs k))
    (fun _ => continuous_const.mul (hf.mul hF)) hx.1 ?_ i
  intro y hy hyx k
  change F x * (c k * f y) ≤ c k * (f y * F y)
  rw [← mul_assoc (c k), mul_comm (F x)]
  exact mul_le_mul_of_nonneg_left (hanti ⟨hy,hyx.trans hx.2⟩ hx hyx)
    (mul_nonneg (hc k) (h₀ y))

private theorem bounded (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (hF : Continuous F) :
    Relation.Bounded (fun n x => coefficient A c n x * F x) := by
  refine ⟨fun x => Sign.mass A c x * |F x|, Sign.continuous_mass.mul hF.abs, fun n x _ => ?_⟩
  have h (k : ℕ) := coefficient_nonneg hs hA hc k x
  rw [← Finset.sum_mul, abs_mul, abs_of_nonneg (Finset.sum_nonneg fun k _ => h k)]
  have hm := coefficient_sum A c x
  exact mul_le_mul_of_nonneg_right ((hm.summable.sum_le_tsum _ (fun k _ => h k)).trans_eq
    hm.tsum_eq) (abs_nonneg _)

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {w : Weights I Ω}

private theorem relation_coefficient (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (hF : Continuous F) (hanti : AntitoneOn F (Set.Icc 0 1))
    (hz : Relation μ w (fun x => Wick.partition A x * F x) (Wick.partition A)) (n : ℕ) :
    Relation μ w (fun x => coefficient A c n x * F x) (coefficient A c n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [coefficient_zero]; exact hz
  | one => simpa [coefficient_one] using hz.const_mul (le_refl (0:ℝ))
  | more n ih _ =>
    have hp (i : I) : Relation μ w
        (fun x => Wick.path A (fun k y => c k * coefficient A c n y) i x * F x)
        (Wick.path A (fun k y => c k * coefficient A c n y) i) := by
      have h := Relation.path hA (fun k => ih.const_mul (hc k)) i
      exact h.of_le (h.right.mul hF)
        (push hA hc ih.right (coefficient_nonneg hs hA hc n) hF hanti i)
    have he := Relation.sum Finset.univ (fun i => (hp i).const_mul (hc i))
    rw [coefficient_succ hs]
    simpa only [mul_assoc, Finset.sum_mul] using
      he.const_mul (by positivity : 0 ≤ ((n+2:ℕ):ℝ)⁻¹)

theorem relation_mass (hs : ∀ i j, A i j = A j i) (hA : ∀ i j, 0 ≤ A i j)
    (hc : ∀ i, 0 ≤ c i) (hF : Continuous F) (hanti : AntitoneOn F (Set.Icc 0 1))
    (hz : Relation μ w (fun x => Wick.partition A x * F x) (Wick.partition A)) :
    Relation μ w (fun x => Sign.mass A c x * F x) (Sign.mass A c) := by
  refine Relation.series (relation_coefficient hs hA hc hF hanti hz)
    (Sign.continuous_mass.mul hF) Sign.continuous_mass
    (fun x => (coefficient_sum A c x).mul_right (F x)) (coefficient_sum A c)
    (bounded hs hA hc hF) ?_
  simpa only [mul_one] using bounded hs hA hc (continuous_const (y := (1:ℝ)))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Path
end
