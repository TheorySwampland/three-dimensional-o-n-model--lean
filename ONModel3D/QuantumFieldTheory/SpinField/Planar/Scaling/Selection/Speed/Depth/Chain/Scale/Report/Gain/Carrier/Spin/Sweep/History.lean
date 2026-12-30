module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two kernels, coefficient sources and the retained layers of
a finite history. The unrefined solution has at most exponential growth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real MeasureTheory Reference
open Selection.Meet.Reading (Hilbert)
open Selection.Meet (PositiveScale depth)
open Recovery.Letter (Word)
open Feedback (summed)
open Couple (solve total)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

structure History (I : Type) (q : ℕ → Letters A) where
  M : ℕ → ℕ → (I → ℝ) →ₗ[ℝ] I → ℝ
  L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j)
  b : ℕ → ℕ → I → ℝ
  W : ∀ _ j : ℕ, Hilbert (q j)
  w : ℕ → ℕ → ∀ r, Word A r → ℝ

namespace History

variable [Fintype I] {q : ℕ → Letters A} {H : History I q}
    {h : ∀ j S x, 0 < entries (q j) S x} {hh : ∀ j, Homogeneous (q j)}
    {V : ℕ → ∀ l, Word A l → ℝ} {k n : ℕ} {d D r y B : ℝ}

structure Estimates (H : History I q) (h : ∀ j S x, 0 < entries (q j) S x)
    (k n : ℕ) (d D r y : ℝ) : Prop where
  layer : ∀ j ≤ n, ∀ i < j, ∀ x, Decays (q j) (2*k) d (D*r^(j-i))
    (canon (h j) (H.L i j (Pi.single x 1)))
  retained : ∀ j ≤ n, ∀ i ≤ j, Decays (q j) (2*k) d (charge D r y i j) (H.w i j) ∧
    summed (q j) (H.w i j) = H.W i j
  kernel : ∀ j < n, ∀ i < j, ∀ x, ‖H.M i j x‖ ≤ D*r^(j-i)*‖x‖
  source : ∀ j < n, ∀ i ≤ j, ‖H.b i j‖ ≤ charge D r y i j

structure Related (H : History I q) (hh : ∀ j, Homogeneous (q j))
    (V : ℕ → ∀ l, Word A l → ℝ) (k n : ℕ) (d D B : ℝ) : Prop where
  decay : ∀ j ≤ n, Decays (q j) (2*k) d D (V j)
  shifts : ∀ j ≤ n, Couple.Shifts (hh j) (2*k) d B
    (summed (q j) (V j)-total H.M H.L H.b H.W j)

theorem Estimates.solution (e : H.Estimates h k n d D r y)
    (hD : 0 < D) (hr : r ∈ Set.Ioo (0:ℝ) 1) (hy : 0 < y) (hy' : y ≤ 1)
    (j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range j, ‖solve H.M H.b i‖ ≤ 2*margin D r*y⁻¹*(D+2)^j := by
  have hp := margin_pos hD hr.2
  induction j with
  | zero => rw [sum_range_zero]; positivity
  | succ j ih =>
    have h₀ : j < n := hj
    have h₁ := ih h₀.le
    have hb : ‖∑ i ∈ range (j+1), H.b i j‖ ≤ 2*margin D r*y⁻¹ :=
      (norm_sum_le _ _).trans ((sum_le_sum (fun i hi =>
        e.source j h₀ i (Nat.le_of_lt_succ (mem_range.mp hi)))).trans (charge_left hD hr hy hy' j))
    have hm : ‖∑ i ∈ range j, H.M i j (solve H.M H.b i)‖ ≤
        D*∑ i ∈ range j, ‖solve H.M H.b i‖ := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
      exact (e.kernel j h₀ i (mem_range.mp hi) _).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hD.le (pow_le_one₀ hr.1.le hr.2.le)) (norm_nonneg _))
    have he : 2*margin D r*y⁻¹ ≤ 2*margin D r*y⁻¹*(D+2)^j :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hD]))
    rw [sum_range_succ,Couple.solve_eq H.M H.b j,pow_succ]
    refine (add_le_add h₁ ((norm_add_le _ _).trans (add_le_add hm hb))).trans ?_
    linarith only [he,mul_le_mul_of_nonneg_left h₁ hD.le]

def portion (H : History I q) (h : ∀ j S x, 0 < entries (q j) S x) (j : ℕ) :=
  ∑ i ∈ range j, ∑ x, solve H.M H.b i x • canon (h j) (H.L i j (Pi.single x 1))

def remainder (H : History I q) (j : ℕ) :=
  ∑ i ∈ range (j+1), H.w i j

def expense (H : History I q) (D r y : ℝ) (j : ℕ) :=
  Fintype.card I*(D*∑ i ∈ range j, ‖solve H.M H.b i‖)+
    ∑ i ∈ range (j+1), charge D r y i j

theorem expense_power (I : Type) [Fintype I] {D r : ℝ} (hD : 0 < D)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) (L : ℕ) :
    ∃ b : ℕ, ∀ {σ : Type*} {F : Filter σ} {y : σ → ℝ}, PositiveScale F y →
      ∀ᶠ s in F, ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {q : ℕ → Letters A} {H : History I q} {h : ∀ j S x, 0 < entries (q j) S x} {k : ℕ}
        {d : ℝ}, Estimates H h k (3*depth y L s+1) d D r (y s) →
        ∀ j ≤ 3*depth y L s+1, H.expense D r (y s) j ≤ y s^(-(b:ℝ)) := by
  have hR : 1 ≤ D+2 := by linarith only [hD]
  have hp := margin_pos hD hr.2
  obtain ⟨b,hb⟩ := power_price L _ hR
  refine ⟨b+1,?_⟩
  intro σ F y hy
  filter_upwards [hy.pos,hy.zero.eventually_le_const zero_lt_one,
    hb hy ((Fintype.card I*D+1)*(2*margin D r)) (by positivity)] with s hs hs' he
  intro A _ _ _ q H h k d e j hj
  have h₁ : (D+2)^j ≤ (D+2)^(3*depth y L s+2) := pow_le_pow_right₀ hR (by omega)
  have h₂ : 1 ≤ (D+2)^(3*depth y L s+2) := one_le_pow₀ hR
  have h₃ := (e.solution hD hr hs hs' j hj).trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₄ := (charge_left hD hr hs hs' j).trans (le_mul_of_one_le_right (by positivity) h₂)
  rw [Nat.cast_add,Nat.cast_one,show -((b:ℝ)+1) = -b + -1 by ring,Real.rpow_add hs,Real.rpow_neg hs.le 1,Real.rpow_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (inv_nonneg.mpr hs.le))
  unfold expense
  exact (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ hD.le)
    (Nat.cast_nonneg _)) h₄).trans_eq (by ring)

end History
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
