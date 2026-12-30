module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Signed.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Compare
import Mathlib.Tactic.Linarith

/-! Construct the actual signed statistic. The common likelihood
check is used for its first moment alone. The comparison of sums holds
on every matched pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset MeasureTheory Reference Carrier
open Carrier.Feedback (summed Modulo)
open Meet (contrast)
open Meet.Reading (project record)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical

variable {A : Type} [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {k a m M : ℕ} {e : Fin M → Site} {b : Fin M → ∀ l, Word A l → ℝ}
    {f g w : ∀ l, Word A l → ℝ} {c d D S : ℝ}

private theorem small_contrast {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : |log (x/y)| ≤ log 2) : |contrast x y| ≤ 1/3 := by
  have h₁ : x ≤ 2*y :=
    (div_le_iff₀ hy).mp ((Real.log_le_log_iff (div_pos hx hy) zero_lt_two).mp
      ((le_abs_self _).trans h))
  have h₂ : y ≤ 2*x := by
    rw [← div_le_iff₀ hx, ← Real.log_le_log_iff (div_pos hy hx) zero_lt_two,
      ← inv_div, Real.log_inv]
    exact (neg_le_abs _).trans h
  rw [contrast, abs_div, abs_of_pos (add_pos hx hy), div_le_iff₀ (add_pos hx hy), abs_le]
  constructor <;> linarith only [h₁, h₂]

omit [MeasurableSingletonClass A] in
theorem checked_good {x : Word A m} (hx : Clump.checked p q m x) (ha : a ≤ m) :
    Interior.good p q (box a) ((box a).restrict (Carrier.extend x)) := by
  have he : (box a).restrict (Carrier.extend x) = project (Critical.Cut.box_subset ha) x :=
    funext fun i => dite_eq_left (Critical.Cut.box_subset ha i.property)
  rw [he]
  let y := project (Critical.Cut.box_subset ha) x
  have hg : 0 < entries p (box a) y ∧ 0 < entries q (box a) y ∧
      |log (entries p (box a) y / entries q (box a) y)| ≤ log 2 := by
    by_contra hn
    exact hx a ha (mem_filter.mpr ⟨mem_univ _, hn⟩)
  exact small_contrast hg.1 hg.2.1 hg.2.2

omit [MeasurableSingletonClass A] in
theorem checked_score {x : Word A m} (hx : Clump.checked p q m x) (ha : a ≤ m) :
    scored (f-g) a m c e b x = scored (Carrier.Relative.variation p q f g) a m c e b x := by
  suffices he : partialField f a (Carrier.extend x) =
      partialField (sharpen p q f) a (Carrier.extend x) by
    rw [scored, scored, Carrier.Relative.variation, partialField_sub, partialField_sub, he]
  refine sum_congr rfl fun i hi => ?_
  exact (ite_eq_left (checked_good hx ((Nat.le_of_lt_succ (mem_range.mp hi)).trans ha))).symm

/-- A single local statistic supplies both the checked cost and the
two-record comparison at every admissible summation radius. -/
theorem signed_statistic (hQ : Homogeneous q) (hm : a + 1 ≤ m) (hk : 1 ≤ k)
    (hd : 0 < d) (hv : Decays q (2*k) d D (Carrier.Relative.variation p q f g))
    (h : Modulo hQ k M d D (Carrier.Relative.variation p q f g) w)
    (hw : (∫ x, |summed q w x| ∂q.toMeasure) ≤ S) :
    ∃ T : Word A m → ℝ,
      (∑ x ∈ univ.filter (Clump.checked p q m), entries q (box m) x * |T x|) ≤
        S + (1 + 2 * (M : ℝ)) * (D * exp (-(d * (a + 1 : ℕ)))) ∧
      ∀ {r n R : ℕ} {D' θ η E : ℝ}, r + a + 1 ≤ n →
        Signed p q m r n R D' θ (fun x => windowField f a n x - windowField g a n x) η E →
        Signed p q m r n R D' θ (signedSum T n) η E := by
  obtain ⟨c, e, b, he, hb, hu⟩ := h
  refine ⟨scored (f-g) a m c e b, ?_, fun {_ _ _ _ _ _ _} hn hs => hs.scored hm hn he c b⟩
  have ht := scored_error hQ hm hk hd hv he hb hu
  let V := scored (Carrier.Relative.variation p q f g) a m c e b
  refine le_trans ?_ ((word_abs_le V (summed q w)).trans (add_le_add hw ht))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (Clump.checked p q m) univ) (fun x _ _ => mul_nonneg measureReal_nonneg (abs_nonneg _)))
  exact le_of_eq (sum_congr rfl fun x hx => congrArg (fun y => entries q (box m) x * |y|)
    (checked_score (mem_filter.mp hx).2 (by omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
