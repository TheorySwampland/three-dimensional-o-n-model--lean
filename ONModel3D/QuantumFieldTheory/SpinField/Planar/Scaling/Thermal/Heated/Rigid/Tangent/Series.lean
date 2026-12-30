module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Window
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! Stability of the value of a corrected series at a dose
tending to zero. The constant coefficients may move with the
mesh, without converging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Filter PowerSeries
open Dose (value term)
open Exclusion (majorant)
open scoped Topology

variable {f g h k s : ℕ → ℝ} {P : ℕ → PowerSeries ℝ} {B c : ℝ}

structure Near (f g : ℕ → ℝ) : Prop where
  small : Tendsto (fun i => f i - g i) atTop (𝓝 0)
  bounded : IsBoundedUnder (· ≤ ·) atTop (norm ∘ g)

theorem Near.divisor (hf : Near f g) (hs : Tendsto s atTop (𝓝 1)) :
    Near (fun i => f i / s i) g := by
  have ht := ((hf.small).div hs one_ne_zero)
  have hh := hf.bounded
  have hd := (hs.inv₀ one_ne_zero).sub_const 1
  rw [inv_one,sub_self] at hd
  have he := ht.add (isBoundedUnder_le_mul_tendsto_zero hh hd)
  rw [zero_div,add_zero] at he
  refine ⟨he.congr' ?_,hh⟩
  filter_upwards [hs.eventually_ne one_ne_zero] with i hi
  rw [Pi.div_apply]
  field_simp
  ring

theorem Near.product (hf : Near f g) (hk : Near h k) :
    Tendsto (fun i => f i * h i - g i * k i) atTop (𝓝 0) := by
  have ht := (hf.small.mul hk.small).add ((hf.small.zero_mul_isBoundedUnder_le hk.bounded).add
    (isBoundedUnder_le_mul_tendsto_zero hf.bounded hk.small))
  rw [zero_mul,zero_add,zero_add] at ht
  exact ht.congr fun i => by ring

theorem term_zero (P : PowerSeries ℝ) : Summable (term P 0) ∧ value P 0 = constantCoeff P := by
  constructor
  · exact (summable_of_ne_finset_zero (s := {0}) fun i hi =>
      by rw [term,zero_pow (Finset.notMem_singleton.mp hi),zero_mul])
  simp [value,term,zero_pow_eq,coeff_zero_eq_constantCoeff_apply]

theorem series_change (hs : Tendsto s atTop (𝓝[≥] 0)) (hB : 0 < B) (hc : 0 < c)
    (hp : ∀ᶠ i in atTop, ∀ n, ‖coeff n (P i)‖ ≤ majorant B c n) :
    (∀ᶠ i in atTop, Summable (term (P i) (s i))) ∧
      Near (fun i => value (P i) (s i)) (fun i => value (P i) 0) := by
  obtain ⟨hl,h₀⟩ := tendsto_nhdsWithin_iff.mp hs
  have ht : ∀ᶠ i in atTop, Summable (term (P i) (s i)) ∧
      |value (P i) (s i) - value (P i) 0| ≤ s i * Dose.tail B c := by
    filter_upwards [hp,h₀,hl.eventually_le_const zero_lt_one] with i hi hi₀ hi₁
    rw [(term_zero _).2]
    exact Dose.series_bound hB hc hi ⟨hi₀,hi₁⟩
  refine ⟨ht.mono fun _ hi => hi.1,?_,?_⟩
  · have h := hl.mul_const (Dose.tail B c)
    rw [zero_mul] at h
    exact squeeze_zero_norm' (ht.mono fun i hi => (Real.norm_eq_abs _).trans_le hi.2) h
  refine ⟨majorant B c 0,?_⟩
  change ∀ᶠ i in atTop, ‖value (P i) 0‖ ≤ majorant B c 0
  filter_upwards [hp] with i hi
  rw [(term_zero _).2,← coeff_zero_eq_constantCoeff_apply]
  exact hi 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
