module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Deletion.Word

/-! A nonnegative sum of word integrals acts on residual readings before division by the partition function. Interchanging two chains is an exact identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
variable {I : Type} [DecidableEq I] {q r : I → ℝ} {a b : I} {u v : List I}
    {F H : (I → ℝ) → ℝ≥0∞}

theorem integrate_add (u : List I) (hf : Measurable F) (H : (I → ℝ) → ℝ≥0∞) (q : I → ℝ) :
    integrate u (fun r => F r + H r) q = integrate u F q + integrate u H q := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [integrate,primitive,ih]
    exact lintegral_add_left ((measurable_integrate u hf).comp (measurable_change a q)) _

theorem integrate_pair (hu : ∀ i ∈ u, q i = 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hm : ∀ s : I → ℝ, 0 ≤ s → s ≤ 1 → F s ≤ H (q*s)) :
    integrate u F r ≤ integrate u H (q*r) := by
  induction u generalizing r with
  | nil => exact hm r hr hr'
  | cons i u ih =>
    exact Prediction.hold_pair (q := q) (h := initial r) (k := initial (q*r)) rfl
      (hu i List.mem_cons_self) hr hr'
      (f := fun t => integrate u F (t 0)) (f' := fun t => integrate u H (t 0))
      fun t s hs ht ht' => hs.symm ▸ ih (List.forall_mem_cons.mp hu).2 ht ht'

theorem integrate_mono (u : List I) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hm : ∀ s : I → ℝ, 0 ≤ s → s ≤ 1 → F s ≤ H s) :
    integrate u F q ≤ integrate u H q := by
  simpa only [one_mul] using integrate_pair (u := u) (q := 1) (F := F) (H := H)
    (fun _ _ => rfl) hq hQ (by simpa only [one_mul] using hm)

abbrev Kernel (I : Type) := List I → ℝ≥0∞
abbrev Reading (I : Type) := (I → ℝ) → ℝ≥0∞

def act (b : Kernel I) (F : Reading I) (q : I → ℝ) := ∑' w, b w * integrate w F q

variable [Countable I] {b c : Kernel I}
theorem measurable_act (b : Kernel I) (hf : Measurable F) : Measurable (act b F) :=
  Measurable.tsum fun w => (measurable_integrate w hf).const_mul (b w)

theorem act_comm (b c : Kernel I) (hf : Measurable F) :
    act b (act c F) = act c (act b F) := by
  funext q
  have hm (v) : Measurable fun y => c v * integrate v F y :=
    (measurable_integrate v hf).const_mul _
  have hn (v) : Measurable fun y => b v * integrate v F y :=
    (measurable_integrate v hf).const_mul _
  unfold act
  simp only [fun u => integrate_sum u hm,fun u => integrate_sum u hn,
    fun u v => integrate_smul u (measurable_integrate v hf),
    ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun v => tsum_congr fun u => by rw [integrate_comm _ _ hf,mul_left_comm]

omit [Countable I] in
theorem act_add (b : Kernel I) (hf : Measurable F) (H : Reading I) (q : I → ℝ) :
    act b (fun r => F r + H r) q = act b F q + act b H q := by
  simp only [act,integrate_add _ hf,mul_add,tsum_add]

omit [Countable I] in
theorem act_scale (b : Kernel I) (hf : Measurable F) (c : ℝ≥0∞) (q : I → ℝ) :
    act b (fun r => c * F r) q = c * act b F q := by
  simp only [act,integrate_smul _ hf,← ENNReal.tsum_mul_left]
  exact tsum_congr fun _ => mul_left_comm ..

omit [Countable I] in
theorem act_mono (hb : b ≤ c) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hm : ∀ s : I → ℝ, 0 ≤ s → s ≤ 1 → F s ≤ H s) :
    act b F q ≤ act c H q :=
  tsum_le_tsum fun w => mul_le_mul' (hb w) (integrate_mono w hq hQ hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
