module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.Table
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Closure rules for the tame and the smooth functions of the table, moderate.md, section 四,
and the integration by parts for a product, as it is used in center/triangular.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep

open MeasureTheory

variable {I C : Type}

namespace Tame

variable {f g : Table I C → ℝ}

theorem const (c : ℝ) : Tame fun _ : Table I C => c :=
  ⟨measurable_const, |c|, fun _ _ => le_rfl⟩

theorem coordinate (κ : I × C) : Tame fun z : Table I C => z κ :=
  ⟨measurable_pi_apply κ, 1, fun _ hz => hz κ⟩

theorem add (hf : Tame f) (hg : Tame g) : Tame fun z => f z + g z := by
  obtain ⟨K, hK⟩ := hf.bounded
  obtain ⟨L, hL⟩ := hg.bounded
  exact ⟨hf.measurable.add hg.measurable, K + L, fun z hz =>
    (abs_add_le _ _).trans (add_le_add (hK z hz) (hL z hz))⟩

theorem mul (hf : Tame f) (hg : Tame g) : Tame fun z => f z * g z := by
  obtain ⟨K, hK⟩ := hf.bounded
  obtain ⟨L, hL⟩ := hg.bounded
  refine ⟨hf.measurable.mul hg.measurable, K * L, fun z hz => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hK z hz) (hL z hz) (abs_nonneg _) ((abs_nonneg _).trans (hK z hz))

theorem const_mul (c : ℝ) (hf : Tame f) : Tame fun z => c * f z := (const c).mul hf

theorem neg (hf : Tame f) : Tame fun z => -f z := by
  simpa using hf.const_mul (-1)

theorem sub (hf : Tame f) (hg : Tame g) : Tame fun z => f z - g z := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Tame f) (n : ℕ) : Tame fun z => f z ^ n := by
  induction n with
  | zero => simpa using const 1
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem sum {ι : Type*} (s : Finset ι) {f : ι → Table I C → ℝ} (hf : ∀ i ∈ s, Tame (f i)) :
    Tame fun z => ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

/-- A case distinction which does not depend on the table. -/
theorem ite (p : Prop) [Decidable p] (hf : Tame f) (hg : Tame g) :
    Tame fun z => if p then f z else g z := by
  by_cases h : p <;> simpa [h]

theorem indicator {O : Set (Table I C)} (hO : MeasurableSet O) (hf : Tame f) :
    Tame (O.indicator f) := by
  obtain ⟨K, hK⟩ := hf.bounded
  refine ⟨hf.measurable.indicator hO, K, fun z hz => ?_⟩
  by_cases h : z ∈ O
  · simpa [h] using hK z hz
  · simpa [h] using (abs_nonneg _).trans (hK z hz)

end Tame

namespace Smooth

variable [DecidableEq I] [DecidableEq C] {κ : I × C} {f f' g g' : Table I C → ℝ}

theorem congr (hf : Smooth κ f f') (h : ∀ z, f' z = g' z) : Smooth κ f g' :=
  (funext h : f' = g') ▸ hf

/-- A tame function which does not read the coordinate has derivative zero. -/
theorem still (hf : Tame f) (h : ∀ z t, f (Function.update z κ t) = f z) :
    Smooth κ f fun _ => 0 :=
  ⟨hf, .const 0, fun z => by simpa only [h] using hasDerivAt_const (z κ) (f z)⟩

theorem const (c : ℝ) : Smooth κ (fun _ => c) fun _ => 0 := still (.const c) fun _ _ => rfl

theorem coordinate (κ : I × C) : Smooth κ (fun z => z κ) fun _ => 1 :=
  ⟨.coordinate κ, .const 1, fun z => by simpa using hasDerivAt_id' (z κ)⟩

theorem coordinate_ite (l κ : I × C) :
    Smooth κ (fun z => z l) fun _ => if l = κ then 1 else 0 := by
  by_cases h : l = κ
  · subst h
    simpa using coordinate l
  · simpa [h] using still (κ := κ) (.coordinate l) fun z t => by simp [h]

theorem add (hf : Smooth κ f f') (hg : Smooth κ g g') :
    Smooth κ (fun z => f z + g z) fun z => f' z + g' z :=
  ⟨hf.tame.add hg.tame, hf.tame'.add hg.tame', fun z => (hf.deriv z).add (hg.deriv z)⟩

theorem mul (hf : Smooth κ f f') (hg : Smooth κ g g') :
    Smooth κ (fun z => f z * g z) fun z => f' z * g z + f z * g' z :=
  ⟨hf.tame.mul hg.tame, (hf.tame'.mul hg.tame).add (hf.tame.mul hg.tame'), fun z => by
    have := (hf.deriv z).mul (hg.deriv z)
    simp only [Function.update_eq_self] at this
    exact this⟩

/-- A tame factor which does not read the coordinate. -/
theorem still_mul (hf : Tame f) (h : ∀ z t, f (Function.update z κ t) = f z)
    (hg : Smooth κ g g') : Smooth κ (fun z => f z * g z) fun z => f z * g' z :=
  ((still hf h).mul hg).congr fun z => by simp

theorem const_mul (c : ℝ) (hf : Smooth κ f f') :
    Smooth κ (fun z => c * f z) fun z => c * f' z := still_mul (.const c) (fun _ _ => rfl) hf

theorem neg (hf : Smooth κ f f') : Smooth κ (fun z => -f z) fun z => -f' z := by
  simpa using hf.const_mul (-1)

theorem sub (hf : Smooth κ f f') (hg : Smooth κ g g') :
    Smooth κ (fun z => f z - g z) fun z => f' z - g' z := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

theorem sum {ι : Type*} (s : Finset ι) {f f' : ι → Table I C → ℝ}
    (hf : ∀ i ∈ s, Smooth κ (f i) (f' i)) :
    Smooth κ (fun z => ∑ i ∈ s, f i z) fun z => ∑ i ∈ s, f' i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (κ := κ) 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

theorem ite (p : Prop) [Decidable p] (hf : Smooth κ f f') (hg : Smooth κ g g') :
    Smooth κ (fun z => if p then f z else g z) fun z => if p then f' z else g' z := by
  by_cases h : p <;> simpa [h]

/-- Restriction to a measurable set which does not read the coordinate. -/
theorem indicator {O : Set (Table I C)} (hO : MeasurableSet O)
    (h : ∀ z t, Function.update z κ t ∈ O ↔ z ∈ O) (hf : Smooth κ f f') :
    Smooth κ (O.indicator f) (O.indicator f') := by
  have e (u : Table I C → ℝ) : O.indicator u = fun z => O.indicator (fun _ => 1) z * u z := by
    funext z
    by_cases hz : z ∈ O <;> simp [hz]
  rw [e f, e f']
  refine still_mul (.indicator hO (.const 1)) (fun z t => ?_) hf
  by_cases hz : z ∈ O
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem ((h z t).2 hz)]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (mt (h z t).1 hz)]

end Smooth

variable [Fintype I] [DecidableEq I] [DecidableEq C] {D : Data I C}

namespace Data.Valid

theorem tame_mag (hD : D.Valid) (i : I) : Tame (D.mag i) :=
  ⟨hD.measurable_mag i, 1, fun z _ =>
    abs_le.2 ⟨by linarith [hD.mag_nonneg i z], hD.mag_le_one i z⟩⟩

theorem tame_two (hD : D.Valid) (i j : I) : Tame (D.two i j) :=
  ⟨hD.measurable_two i j, 1, fun z _ =>
    abs_le.2 ⟨by linarith [hD.two_nonneg i j z], hD.two_le_one i j z⟩⟩

end Data.Valid

/-- Tame by the closure rules, from the hypotheses in the context. -/
macro "tame_table" : tactic => `(tactic| repeat' first
  | assumption
  | exact Tame.const _
  | exact Tame.coordinate _
  | exact Data.Valid.tame_mag (by assumption) _
  | exact Data.Valid.tame_two (by assumption) _ _
  | with_reducible apply Tame.add
  | with_reducible apply Tame.sub
  | with_reducible apply Tame.mul
  | with_reducible apply Tame.neg
  | with_reducible apply Tame.pow
  | with_reducible apply Tame.ite
  | with_reducible refine Tame.sum _ fun _ _ => ?_)

omit [DecidableEq I] [DecidableEq C] in
theorem Data.tame_drift (D : Data I C) (κ : I × C) : Tame (D.drift κ) := by
  unfold Data.drift
  tame_table

namespace Data.Valid

variable {κ : I × C} {w w' φ φ' : Table I C → ℝ}

theorem tame_source (hD : D.Valid) (κ : I × C) : Tame (D.source κ) := by
  have := D.tame_drift κ
  unfold Data.source
  tame_table

theorem tame_sourceTwo (hD : D.Valid) (x : I) (κ : I × C) : Tame (D.sourceTwo x κ) := by
  have := D.tame_drift κ
  unfold Data.sourceTwo
  tame_table

theorem tame_flux (hD : D.Valid) (hw : Tame w) (hw' : Tame w') : Tame (D.flux κ w w') := by
  have := hD.tame_source κ
  unfold Data.flux
  tame_table

theorem tame_cost (hD : D.Valid) (hw : Tame w) (hw' : Tame w') : Tame (D.cost κ w w') := by
  unfold Data.cost
  tame_table

end Data.Valid

/-- A tame function is integrable, because the law is a probability on the cube. -/
theorem Tame.integrable {f : Table I C → ℝ} (hf : Tame f) (hD : D.Valid) :
    Integrable f D.law := by
  have := hD.probability
  obtain ⟨K, hK⟩ := hf.bounded
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable K ?_
  filter_upwards [hD.cube] with z hz using hK z hz

/-- The drift is linear in the table. -/
theorem Data.smooth_drift (D : Data I C) (κ l : I × C) :
    Smooth l (D.drift κ) fun _ =>
      (if κ.2 = l.2 then D.link κ.1 l.1 else 0) - if κ = l then 2 * D.ease κ.1 else 0 := by
  refine ((Smooth.sum Finset.univ fun y _ =>
    (Smooth.coordinate_ite (y, κ.2) l).const_mul (D.link κ.1 y)).sub
      ((Smooth.coordinate_ite κ l).const_mul (2 * D.ease κ.1))).congr fun z => ?_
  by_cases h : κ.2 = l.2 <;> simp [h, Prod.ext_iff]

/-- The integration by parts against a smooth function. -/
theorem Data.Valid.pair (hD : D.Valid) {κ : I × C} {w w' φ φ' : Table I C → ℝ}
    (hφ : Smooth κ φ φ') (hw : Smooth κ w w') :
    ∫ z, φ z * D.flux κ w w' z ∂D.law = ∫ z, D.mag κ.1 z * w z * φ' z ∂D.law := by
  have := hφ.tame
  have := hφ.tame'
  have := hw.tame
  have := hw.tame'
  have hf : Tame fun z => φ z * D.flux κ w w' z := hφ.tame.mul (hD.tame_flux hw.tame hw.tame')
  have hg : Tame fun z => D.mag κ.1 z * w z * φ' z := by tame_table
  have h := hD.parts κ _ _ (hφ.mul hw)
  rw [← sub_eq_zero, ← integral_sub (hf.integrable hD) (hg.integrable hD), ← neg_eq_zero,
    ← integral_neg, ← h]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [Data.flux]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep
end
