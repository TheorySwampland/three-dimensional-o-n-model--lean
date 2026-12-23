module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Mass
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! A walk in space with independent spherically symmetric increments of total mass at most one. Its positions before leaving a set are recorded by a sequence of finite measures. The renewal identity is the resolvent equation of the constant rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal

variable {U k : Space → ℝ≥0∞} {c : ℝ≥0∞} {S T : Set Space} {f g : Space → ℝ≥0∞} {x z : Space}

/-- The step law of a constant rate `c` in the potential `U`. -/
structure Step (U k : Space → ℝ≥0∞) (c : ℝ≥0∞) : Prop where
  measurable : Measurable k
  radial : ∀ y z, ‖y‖ = ‖z‖ → k y = k z
  total : ∫⁻ y, k y ≤ 1
  renew : ∀ t x, c * seen U t x = (∫⁻ y in ball 0 t, k (y-x)) +
    ∫⁻ z, k (z-x) * (c * seen U t z)

/-- One step tested against a function. -/
def average (k f : Space → ℝ≥0∞) (x : Space) : ℝ≥0∞ := ∫⁻ y, k (y-x) * f y

theorem measurable_shift (hk : Measurable k) :
    Measurable fun p : Space × Space => k (p.2-p.1) :=
  hk.comp (measurable_snd.sub measurable_fst)

theorem measurable_average (hk : Measurable k) (hf : Measurable f) : Measurable (average k f) :=
  Measurable.lintegral_prod_right' (f := fun p : Space × Space => k (p.2-p.1) * f p.2)
    ((measurable_shift hk).mul (hf.comp measurable_snd))

theorem average_add (hk : Measurable k) (hf : Measurable f) (g : Space → ℝ≥0∞) (x : Space) :
    average k (fun y => f y + g y) x = average k f x + average k g x := by
  simp only [average,mul_add]
  exact lintegral_add_left ((hk.comp (measurable_id.sub_const x)).mul hf) _

theorem average_mono (h : ∀ y, f y ≤ g y) (x : Space) : average k f x ≤ average k g x :=
  lintegral_mono fun y => mul_le_mul_right (h y) _

theorem average_const (hk : Measurable k) (r : ℝ≥0∞) (x : Space) :
    average k (fun _ => r) x = (∫⁻ y, k y) * r := by
  rw [average,lintegral_mul_const _
    (show Measurable fun y => k (y-x) from hk.comp (measurable_id.sub_const x)),
    lintegral_sub_right_eq_self k x]

theorem average_shift (k f : Space → ℝ≥0∞) (x : Space) :
    average k f x = ∫⁻ y, k y * f (y+x) := by
  rw [average,← lintegral_add_right_eq_self _ x]
  simp only [add_sub_cancel_right]

/-- The positions after one step from `ν` which lie in `S`. -/
def next (k : Space → ℝ≥0∞) (S : Set Space) (ν : Measure Space) : Measure Space :=
  (volume.withDensity fun y => ∫⁻ z, k (y-z) ∂ν).restrict S

theorem lintegral_next (hk : Measurable k) (hS : MeasurableSet S) (ν : Measure Space) [SFinite ν]
    (hf : Measurable f) : (∫⁻ y, f y ∂next k S ν) = ∫⁻ z, average k (S.indicator f) z ∂ν := by
  have hm : Measurable fun p : Space × Space => k (p.1-p.2) :=
    hk.comp (measurable_fst.sub measurable_snd)
  have hd : Measurable fun y => ∫⁻ z, k (y-z) ∂ν := hm.lintegral_prod_right'
  have hi := hf.indicator hS
  rw [next,← lintegral_indicator hS,lintegral_withDensity_eq_lintegral_mul _ hd hi]
  simp only [Pi.mul_apply,average]
  rw [lintegral_lintegral_swap ((hk.comp (measurable_snd.sub measurable_fst)).mul
    (hi.comp measurable_snd)).aemeasurable]
  exact lintegral_congr fun y => (lintegral_mul_const _
    (hk.comp (measurable_const.sub measurable_id))).symm

/-- The positions after `n` steps, all of them in `S`. -/
def occupy (k : Space → ℝ≥0∞) (S : Set Space) (x : Space) : ℕ → Measure Space
  | 0 => Measure.dirac x
  | n+1 => next k S (occupy k S x n)

instance (n : ℕ) : SFinite (occupy k S x n) := by
  cases n with
  | zero => exact inferInstanceAs (SFinite (Measure.dirac x))
  | succ n => exact inferInstanceAs (SFinite ((volume.withDensity _).restrict S))

theorem occupy_zero (hf : Measurable f) : (∫⁻ y, f y ∂occupy k S x 0) = f x :=
  lintegral_dirac' x hf

theorem occupy_succ (hk : Measurable k) (hS : MeasurableSet S) (hf : Measurable f) (n : ℕ) :
    (∫⁻ y, f y ∂occupy k S x (n+1)) = ∫⁻ z, average k (S.indicator f) z ∂occupy k S x n :=
  lintegral_next hk hS _ hf

/-- A function which grows by at most `r` on average in one step pays for the
rewards collected before the walk leaves `S`. -/
theorem reward (hk : Measurable k) (hS : MeasurableSet S) (hg : Measurable g) (hf : Measurable f)
    {r : ℝ≥0∞} (h : ∀ z, average k (S.indicator g) z + f z ≤ g z + r) (a n : ℕ) :
    (∑ i ∈ Finset.range n, ∫⁻ y, f y ∂occupy k S x (a+i)) + ∫⁻ y, g y ∂occupy k S x (a+n) ≤
      (∫⁻ y, g y ∂occupy k S x a) +
        r * ∑ i ∈ Finset.range n, occupy k S x (a+i) univ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh : (∫⁻ y, g y ∂occupy k S x (a+n+1)) + (∫⁻ y, f y ∂occupy k S x (a+n)) ≤
        (∫⁻ y, g y ∂occupy k S x (a+n)) + r * occupy k S x (a+n) univ := by
      rw [occupy_succ hk hS hg,← lintegral_add_right _ hf]
      refine (lintegral_mono h).trans_eq ?_
      rw [lintegral_add_right _ measurable_const,lintegral_const]
    rw [Finset.sum_range_succ,Finset.sum_range_succ,mul_add,← add_assoc a n 1,add_assoc,
      add_comm (∫⁻ y, f y ∂_)]
    refine (add_le_add le_rfl hh).trans ?_
    rw [← add_assoc,← add_assoc]
    exact add_le_add ih le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
