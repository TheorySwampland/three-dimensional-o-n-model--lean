module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Increment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local precision budget retained under restriction to any smaller cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction

open MeasureTheory Finset

namespace Frame

variable {Ω I ι : Type} [MeasurableSpace Ω] [Fintype ι]
    {T : Frame Ω I ι} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : ℕ → ℝ} {K : ℝ} {x y : I} {R r : ℕ}

def cost (T : Frame Ω I ι) (G : ℕ → ℝ) (x : I) (R : ℕ) (k : ι) :=
  if T.d x (T.site k) ≤ R/2 then (T.amp k * G (T.d x (T.site k) / 4)^2 / G R)^2 else 0

omit [Fintype ι] in
theorem cost_nonneg (T : Frame Ω I ι) (G : ℕ → ℝ) (x : I) (R : ℕ) (k : ι) :
    0 ≤ T.cost G x R k := by
  unfold cost
  split
  · exact sq_nonneg _
  · exact le_rfl

/-- Every subcube has a noiseless wall proxy. The total budget is a
weighted sum of the squared amplitudes, so overlapping readings add. -/
structure Budget (T : Frame Ω I ι) (μ : Measure Ω) (G : ℕ → ℝ) (K : ℝ)
    (x : I) (R : ℕ) : Prop where
  one : 1 ≤ K
  initial : 1 ≤ G 0
  pos : ∀ t, t ≤ R → 0 < G t
  bound : ∀ t, t ≤ R → 2*G (t/2) ≤ K * G t
  wall : ∀ y t, T.d x y + t ≤ R → T.Wall μ G y t
  amp : ∀ y t, T.d x y + t ≤ R → ∀ k, T.d y (T.site k) ≤ t/2 →
    0 ≤ T.amp k ∧ T.amp k ≤ 1 ∧ T.amp k ≤ G (T.d y (T.site k) / 4)
  charge : ∀ y t, T.d x y + t ≤ R →
    (1 + price) * ∑ k, T.cost G y t k ≤ 1/2

omit [IsProbabilityMeasure μ] in
theorem Budget.inner (h : T.Budget μ G K x R) (he : T.d x y + r ≤ R) :
    T.Budget μ G K y r where
  one := h.one
  initial := h.initial
  pos t ht := h.pos t (by omega)
  bound t ht := h.bound t (by omega)
  wall z t hu := h.wall z t (by have := T.triangle x y z; omega)
  amp z t hu := h.amp z t (by have := T.triangle x y z; omega)
  charge z t hu := h.charge z t (by have := T.triangle x y z; omega)

omit [IsProbabilityMeasure μ] in
theorem Budget.partial (h : T.Budget μ G K x R) (A : Finset ι) :
    price * ∑ k ∈ A, T.cost G x R k ≤ 1/2 := by
  have ht := h.charge x R (by simp [T.self])
  have hu : ∑ k ∈ A, T.cost G x R k ≤ ∑ k, T.cost G x R k :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => cost_nonneg ..)
  have hv := mul_le_mul_of_nonneg_left hu price_nonneg
  rw [add_mul,one_mul] at ht
  linarith only [ht,hv,show 0 ≤ ∑ k, T.cost G x R k from sum_nonneg fun _ _ => cost_nonneg ..]

omit [IsProbabilityMeasure μ] in
theorem Budget.individual (h : T.Budget μ G K x R) (k : ι) (hk : T.d x (T.site k) ≤ R/2) :
    T.amp k * G (T.d x (T.site k) / 4)^2 / G R ≤ 1 := by
  have ht := h.charge x R (by simp [T.self])
  have hs : T.cost G x R k ≤ ∑ j, T.cost G x R j :=
    single_le_sum (f := T.cost G x R) (fun j _ => T.cost_nonneg G x R j) (mem_univ k)
  have hh : 0 ≤ price * ∑ j, T.cost G x R j :=
    mul_nonneg price_nonneg (sum_nonneg fun _ _ => cost_nonneg ..)
  rw [add_mul,one_mul] at ht
  rw [cost, ite_eq_left hk] at hs
  linarith only [ht,hs,hh,sq_nonneg (T.amp k * G (T.d x (T.site k) / 4)^2 / G R - 1)]

def Predicts (T : Frame Ω I ι) (μ : Measure Ω) (G : ℕ → ℝ) (K : ℝ)
    (x : I) (R : ℕ) : Prop :=
  ∀ (A : Finset ι) (c : Fin 2) (Y : Ω → ℝ), Test Y 1 → T.Away x R Y →
    moment μ (T.table A) (fun ω => T.spin x c ω * Y ω) 16 ≤ (K*G R)^16

omit [IsProbabilityMeasure μ] in
theorem Predicts.single (h : T.Predicts μ G K x R) (A : Finset ι) (c : Fin 2) :
    moment μ (T.table A) (T.spin x c) 16 ≤ (K*G R)^16 := by
  simpa only [mul_one] using h A c (fun _ => 1) ⟨measurable_const, fun _ => (abs_one).le⟩
    (fun _ _ _ => rfl)

omit [IsProbabilityMeasure μ] in
theorem Predicts.multiple (h : T.Predicts μ G K x R) (A : Finset ι) (c : Fin 2)
    {Y : Ω → ℝ} (hy : Test Y (G R)) (he : T.Away x R Y) (hp : 0 < G R) :
    moment μ (T.table A) (fun ω => Y ω * T.spin x c ω) 16 ≤ (K*G R^2)^16 := by
  have hh : Test (fun ω => Y ω / G R) 1 := by
    simpa only [abs_of_pos hp, div_self hp.ne'] using hy.div (G R)
  have ht := h A c _ hh (fun σ τ h => congrArg (· / G R) (he σ τ h))
  have hx : (fun ω => Y ω * T.spin x c ω) =
      fun ω => G R * (T.spin x c ω * (Y ω/G R)) := by
    funext ω
    rw [mul_left_comm, mul_div_cancel₀ _ hp.ne', mul_comm]
  rw [hx, moment_const_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ G R ^ 16)).trans_eq
    (by rw [← mul_pow]; congr 1; ring)

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction
end
