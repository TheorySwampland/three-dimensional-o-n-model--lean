module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A finite test for a small rejection probability

The smaller wall and the trial see the same majorants. The raw
moment estimate tests the off-diagonal interactions and the new
column separately. The diagonal enters through the clipping test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open Signs Signs.Tail

variable {X : ℝ} {D : Finset White.Tag}

structure Control (A : Finset Tag) (c : Copies X D 1) (j : Tag)
    (m : Tag → ℝ) (B : Tag → Tag → ℝ) (r q : ℕ) (b : ℝ) : Prop where
  small : Small (insert j A) m B q
  even : Even q
  order : 2 ≤ q
  clips : (insert j A).card * rate q ≤ 1 / 2
  nonneg : 0 ≤ b
  unit : b ≤ 1
  wall : 2 * Copy.bulk A c (2 * price r) m B ≤ b
  pair : Copy.bulk A c (2 * (2 * price r)) m B ≤ 1 / 2
  trial : 4 * m j ^ 2 * Copy.bulk A c (2 * price r) m B +
    8 * (2 * price r) * Copy.column A c j B ≤ b

variable {A : Finset Tag} {c : Copies X D 1} {j : Tag} {m : Tag → ℝ} {B : Tag → Tag → ℝ}
    {v b : ℝ} {r q : ℕ} {μ : Channel.State}

theorem allowance_mono (hv : 0 < v) (b : ℝ) (r : ℕ) {A L : Finset Tag}
    (h : A ⊆ L) (q : ℕ) : allowance v b r A q ≤ allowance v b r L q :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h))
      (by norm_num)) (rate_nonneg _)) (by positivity))

namespace Control

variable (h : Control A c j m B r q b)

include h

theorem small_old : Small A m B q := by
  have ht := subset_insert j A
  exact ⟨fun i hi => h.small.single i (ht hi),
    fun i hi k hk => h.small.pair i (ht hi) k (ht hk),
    fun S hs => h.small.mass S (hs.trans ht)⟩

theorem bulk_half : Copy.bulk A c (2 * price r) m B ≤ 1/2 :=
  by linarith [h.wall,h.unit]

theorem wall_le (hc : Disjoint (insert j A) c.labels) (hw : WordBound μ (A ∪ c.labels) m B)
    (hB : ∀ i k, B i k = B k i) (hv : 0 < v) :
    (∫⁻ y, ENNReal.ofReal (excess v (centeredValue μ X D A y (fun _ => 1))) ∂referenceLaw) ≤
      ENNReal.ofReal (allowance v b r (insert j A) q) := by
  have hs := subset_insert j A
  have hn := le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card hs)) (rate_nonneg q)) h.clips
  exact (excess_old c (hc.mono_left hs) hw hB h.small_old h.order h.even hn le_rfl h.bulk_half hv
    h.nonneg h.wall).trans (ENNReal.ofReal_le_ofReal (allowance_mono hv b r hs q))

theorem trial_le (hc : Disjoint (insert j A) c.labels)
    (hw : WordBound μ (insert j A ∪ c.labels) m B) (hB : ∀ i k, B i k = B k i)
    (hj : j ∉ A) (hv : 0 < v) (i : Fin 2) :
    (∫⁻ y, ENNReal.ofReal (excess v
      (centeredValue μ X D A y (Tail.clipped j i))) ∂referenceLaw) ≤
      ENNReal.ofReal (allowance v b r (insert j A) q) :=
  excess_trial c hc hw hB h.small hj h.order h.even h.clips le_rfl h.bulk_half h.pair le_rfl
    hv h.nonneg h.trial i

end Control

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
