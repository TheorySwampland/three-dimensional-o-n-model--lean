module

public import UniqueCFT.Entropy.Submodular
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Relative entropy of a finite observation, defined by bounded
measurable log tests. Both continuous spins and white readings are
allowed as coordinates of an observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual

open MeasureTheory Finset UniqueCFT.Entropy

variable {ι Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]

/-- Agreement of two observations at a specified label. -/
abbrev Agreement (ι Ω : Type) := ι → Ω → Ω → Prop

def Uses (R : Agreement ι Ω) (A : Finset ι) (f : Ω → ℝ) : Prop :=
  ∀ x y, (∀ i ∈ A, R i x y) → f x = f y

structure Test (Ω : Type) [MeasurableSpace Ω] where
  f : Ω → ℝ
  meas : Measurable f
  K : ℝ
  bound : ∀ x, |f x| ≤ K

namespace Test

variable (u : Test Ω)

def zero (Ω : Type) [MeasurableSpace Ω] : Test Ω := ⟨fun _ => 0, measurable_const, 0, by simp⟩

theorem integrable (μ : Measure Ω) [IsFiniteMeasure μ] : Integrable u.f μ :=
  Integrable.of_bound u.meas.aestronglyMeasurable u.K
    (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (u.bound x))

theorem int_exp (μ : Measure Ω) [IsFiniteMeasure μ] :
    Integrable (fun x => Real.exp (u.f x)) μ :=
  Integrable.of_bound u.meas.exp.aestronglyMeasurable (Real.exp u.K)
    (ae_of_all _ fun x => (Real.norm_of_nonneg (Real.exp_pos _).le).trans_le
      (Real.exp_le_exp.mpr (abs_le.mp (u.bound x)).2))

def logMean (μ : Measure Ω) := Real.log (∫ x, Real.exp (u.f x) ∂μ)

theorem lower (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Real.exp (-u.K) ≤ ∫ x, Real.exp (u.f x) ∂μ := by
  simpa using integral_mono (integrable_const (μ := μ) (Real.exp (-u.K))) (u.int_exp μ)
    (fun x => Real.exp_le_exp.mpr (abs_le.mp (u.bound x)).1)

theorem exp_mean (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Real.exp (u.logMean μ) = ∫ x, Real.exp (u.f x) ∂μ :=
  Real.exp_log ((Real.exp_pos _).trans_le (u.lower μ))

theorem mean_bound (μ : Measure Ω) [IsProbabilityMeasure μ] :
    |u.logMean μ| ≤ u.K := by
  apply abs_le.mpr
  constructor <;> rw [← Real.exp_le_exp, u.exp_mean]
  · exact u.lower μ
  simpa using integral_mono (u.int_exp μ) (integrable_const (μ := μ) (Real.exp u.K))
    (fun x => Real.exp_le_exp.mpr (abs_le.mp (u.bound x)).2)

def pull (f : X → Ω) (hf : Measurable f) : Test X :=
  ⟨u.f ∘ f, u.meas.comp hf, u.K, fun x => u.bound (f x)⟩

def value (P Q : Measure Ω) : ℝ := (∫ x, u.f x ∂Q) - u.logMean P

end Test

variable (R : Agreement ι Ω) (P Q : Measure Ω)

def values (A : Finset ι) : Set ℝ :=
  {r | ∃ u : Test Ω, Uses R A u.f ∧ u.value P Q = r}

def cost (A : Finset ι) : ℝ := sSup (values R P Q A)

def Bounded : Prop := ∀ A : Finset ι, BddAbove (values R P Q A)

variable {R P Q} {A B : Finset ι}

theorem values_nonempty (R : Agreement ι Ω) (P Q : Measure Ω) (A : Finset ι) :
    (values R P Q A).Nonempty :=
  ⟨_, Test.zero Ω, fun _ _ _ => rfl, rfl⟩

theorem cost_le {b : ℝ} (h : ∀ u : Test Ω, Uses R A u.f → u.value P Q ≤ b) :
    cost R P Q A ≤ b := by
  apply csSup_le (values_nonempty _ _ _ _)
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

theorem Bounded.le_cost (h : Bounded R P Q) {u : Test Ω} (hu : Uses R A u.f) :
    u.value P Q ≤ cost R P Q A :=
  le_csSup (h A) ⟨u, hu, rfl⟩

omit [MeasurableSpace Ω] in
theorem Uses.mono {f : Ω → ℝ} (h : Uses R A f) (hs : A ⊆ B) : Uses R B f :=
  fun x y he => h x y (fun i hi => he i (hs hi))

/-- Refreshing the coordinate i with a fresh reference variable.
The fresh variable can have a label-dependent type. -/
structure Reset (R : Agreement ι Ω) (P : Measure Ω) (i : ι) (X : Type) [MeasurableSpace X] where
  ρ : ProbabilityMeasure X
  put : Ω × X → Ω
  fresh : MeasurePreserving put (P.prod ρ.toMeasure) P
  fixed : ∀ x z j, j ≠ i → R j (put (x, z)) x
  matchAt : ∀ x y z j, j = i ∨ R j x y → R j (put (x, z)) (put (y, z))

namespace Reset

variable {i : ι} (w : Reset R P i X) (u v : Test Ω)

/-- The log of the conditional integral of the exponential test. -/
def averaged : Test Ω where
  f x := Real.log (∫ z, Real.exp (u.f (w.put (x, z))) ∂w.ρ.toMeasure)
  meas := (((u.meas.comp w.fresh.measurable).exp.stronglyMeasurable.integral_prod_right'
    (ν := w.ρ.toMeasure)).measurable).log
  K := u.K
  bound x := (u.pull (fun z => w.put (x, z))
    (w.fresh.measurable.comp (measurable_const.prodMk measurable_id))).mean_bound w.ρ.toMeasure

theorem exponential (x : Ω) : Real.exp ((w.averaged u).f x) =
    ∫ z, Real.exp (u.f (w.put (x, z))) ∂w.ρ.toMeasure :=
  (u.pull (fun z => w.put (x, z))
    (w.fresh.measurable.comp (measurable_const.prodMk measurable_id))).exp_mean w.ρ.toMeasure

theorem uses [DecidableEq ι] {u : Test Ω} (h : Uses R (insert i A) u.f) : Uses R A (w.averaged u).f := by
  intro x y he
  apply Real.exp_injective
  rw [w.exponential, w.exponential]
  refine integral_congr_ae (ae_of_all _ fun z => congrArg Real.exp (h _ _ ?_))
  intro j hj
  exact w.matchAt _ _ _ _ ((mem_insert.mp hj).imp_right (he j))

theorem unchanged {f : Ω → ℝ} (h : Uses R B f) (hi : i ∉ B) (x : Ω) (z : X) :
    f (w.put (x, z)) = f x :=
  h _ _ (fun j hj => w.fixed x z j (ne_of_mem_of_not_mem hj hi))

theorem refresh [IsProbabilityMeasure P] (u : Test Ω) :
    (∫ x, Real.exp (u.f x) ∂P) =
      ∫ x, ∫ z, Real.exp (u.f (w.put (x, z))) ∂w.ρ.toMeasure ∂P := by
  have hi := w.fresh.integrable_comp_of_integrable (u.int_exp P)
  have he : (∫ x, Real.exp (u.f x) ∂P) =
      ∫ p, Real.exp (u.f (w.put p)) ∂P.prod w.ρ.toMeasure := by
    conv_lhs => rw [← w.fresh.map_eq]
    rw [integral_map w.fresh.measurable.aemeasurable u.meas.exp.aestronglyMeasurable]
  exact he.trans (integral_prod _ hi)

theorem preserve [IsProbabilityMeasure P] : (w.averaged u).logMean P = u.logMean P := by
  unfold Test.logMean
  rw [w.refresh u]
  exact congrArg Real.log (integral_congr_ae (ae_of_all _ fun x => w.exponential u x))

/-- Multiply the exponential of v by the conditional likelihood
supplied by u. -/
def transfer : Test Ω where
  f x := v.f x + u.f x - (w.averaged u).f x
  meas := (v.meas.add u.meas).sub (w.averaged u).meas
  K := v.K + u.K + (w.averaged u).K
  bound x := (abs_sub _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add (v.bound x) (u.bound x))) ((w.averaged u).bound x))

theorem normalize [IsProbabilityMeasure P] [DecidableEq ι] {u v : Test Ω} (hu : Uses R (insert i A) u.f) (hv : Uses R B v.f)
    (hab : A ⊆ B) (hi : i ∉ B) : (w.transfer u v).logMean P = v.logMean P := by
  unfold Test.logMean
  rw [w.refresh (w.transfer u v)]
  apply congrArg Real.log
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have he : ∀ z, Real.exp ((w.transfer u v).f (w.put (x, z))) =
      Real.exp (v.f x) * Real.exp (u.f (w.put (x, z))) / Real.exp ((w.averaged u).f x) := by
    intro z
    change Real.exp (v.f (w.put (x, z)) + u.f (w.put (x, z)) -
      (w.averaged u).f (w.put (x, z))) = _
    rw [w.unchanged hv hi, w.unchanged ((w.uses hu).mono hab) hi,
      Real.exp_sub, Real.exp_add]
  simp only [he, integral_div, integral_const_mul]
  rw [← w.exponential u, mul_div_cancel_right₀ _ (Real.exp_ne_zero _)]

variable [DecidableEq ι] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

include w in
theorem exchange (hf : Bounded R P Q) (hab : A ⊆ B) (hi : i ∉ B) :
    cost R P Q (insert i A) + cost R P Q B ≤ cost R P Q A + cost R P Q (insert i B) := by
  apply (le_sub_iff_add_le).mp
  apply cost_le
  intro u hu
  rw [le_sub_iff_add_le, add_comm (u.value _ _)]
  apply (le_sub_iff_add_le).mp
  apply cost_le
  intro v hv
  have ha := w.uses (u := u) hu
  have ht : Uses R (insert i B) (w.transfer u v).f := by
    intro x y he
    have e : ∀ j ∈ B, R j x y := fun j hj => he j (mem_insert_of_mem hj)
    change v.f x + u.f x - (w.averaged u).f x = v.f y + u.f y - (w.averaged u).f y
    rw [hv x y e, (hu.mono (insert_subset_insert i hab)) x y he, (ha.mono hab) x y e]
  rw [le_sub_iff_add_le]
  apply le_trans _ (add_le_add (hf.le_cost (u := w.averaged u) ha)
    (hf.le_cost (u := w.transfer u v) ht))
  have he : (∫ x, (w.transfer u v).f x ∂Q) =
      (∫ x, v.f x ∂Q) + (∫ x, u.f x ∂Q) - ∫ x, (w.averaged u).f x ∂Q := by
    have hi' : Integrable (fun x => v.f x + u.f x) Q := (v.integrable Q).add (u.integrable Q)
    change (∫ x, v.f x + u.f x - (w.averaged u).f x ∂Q) = _
    rw [integral_sub hi' ((w.averaged u).integrable Q), integral_add (v.integrable Q) (u.integrable Q)]
  unfold Test.value
  rw [w.normalize (u := u) (v := v) hu hv hab hi, w.preserve, he]
  linarith

end Reset

def Independent (R : Agreement ι Ω) (P : Measure Ω) : Prop :=
  ∀ i : ι, ∃ (X : Type) (_ : MeasurableSpace X), Nonempty (Reset R P i X)

variable [DecidableEq ι] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

theorem Independent.block (hr : Independent R P) (hf : Bounded R P Q)
    (hab : A ⊆ B) {D : Finset ι} (hd : Disjoint D B) :
    cost R P Q (A ∪ D) + cost R P Q B ≤ cost R P Q A + cost R P Q (B ∪ D) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert i D hi ih =>
    obtain ⟨X, inst, ⟨w⟩⟩ := hr i
    have hh : i ∉ B := fun hb => disjoint_left.mp hd (mem_insert_self _ _) hb
    have e := w.exchange hf (union_subset_union hab (Subset.refl D))
      (show i ∉ B ∪ D by simp [hi, hh])
    have f := ih (hd.mono_left (subset_insert i D))
    rw [union_insert, union_insert]
    linarith only [e, f]

theorem Independent.submodular (hr : Independent R P) (hf : Bounded R P Q) :
    Submodular (fun A => -cost R P Q A) := by
  intro A B
  have e := hr.block hf (inter_subset_right (s₁ := A) (s₂ := B))
    (show Disjoint (A \ B) B from sdiff_disjoint)
  have h : A ∩ B ∪ (A \ B) = A := by ext i; simp
  rw [h, union_sdiff_self_eq_union, union_comm B A] at e
  linarith only [e]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual
end
