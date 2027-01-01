module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Truncate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! One polynomial budget covers every conditional inverse and weight in the nested boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Chain.Scale.Report.Gain Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Taylor (table)
open UniqueCFT.Report (Law)
open Ladder (Level)
open Real (exp)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} {m n N L k : ℕ} {D U : Finset Site}
    {ν : ProbabilityMeasure Ω}
    {δ ε κ c C M B ρ : ℝ}
open Update (Layers)
open Critical.Cut (box_subset)
open Stress.Fixed.Construction.Mesh.Root.Block (mem_move_box)
variable {H : Layers A} {r : ℕ} {a d T : ℝ}
open PowerSeries WordJet WordJet.Refine
open Marginal (energySeries energy_zero energy_succ weight_one)
open Marginal.Correction (stack reciprocal project_inverse weight_bound)
variable {G : ℕ → Layers A}
variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (hq : ∀ S x, 0 < entries q S x)

def order (k r : ℕ) := (k+1)*input k r

def size (k : ℕ) (z : ℝ) := (k+1:ℝ)*(8*z^4)
def cover (k : ℕ) (z : ℝ) := Marginal.Correction.cost k (size k z)

theorem size_pos (k : ℕ) (hz : 1 ≤ a) : 0 < size k a := by
  have := zero_lt_one.trans_le hz
  unfold size
  positivity

theorem cover_one (k : ℕ) (hz : 1 ≤ a) : 1 ≤ cover k a :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (one_le_pow₀ (le_add_of_nonneg_right (size_pos k hz).le))

theorem size_bounds (k : ℕ) (hM : 1 ≤ M) (hz : (1+(N:ℝ))*M ≤ a) :
    Marginal.Correction.base N k M ≤ size k a ∧ remainder k N M ≤ size k a := by
  have hx : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h₁ : 0 < M := zero_lt_one.trans_le hM
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      _ = 8*((1+(N:ℝ))^3*M) := by ring
      _ ≤ 8*((1+(N:ℝ))^4*M) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by norm_num)) h₁.le) (by norm_num)
      _ ≤ 8*a^4 := by
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_left₀ (by positivity) hz 4)) (by norm_num)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hM (by norm_num)) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_left₀ (by positivity) hz 4)) (by norm_num)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (le_self_pow₀ hM (by norm_num)) (by positivity)

theorem budget (hh : Homogeneous q) (hr : 0 < r) (hd : 0 < d) (hM : 1 ≤ M)
    (hH : ∀ i < k, Decays q (order k r) d M (G i)) (hz : (1+(N:ℝ))*M ≤ a)
    (ht : 0 < m) (hm : m ≤ input k r) :
    BoundedJet (table q hq (box N)) k m (cover k a) (Marginal.weight G N) := by
  have hu : 2 ≤ order k r := (by omega : 2 ≤ 16*r).trans
    ((fit k r).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))
  have he := weight_bound hq hh N ht hd (zero_lt_one.trans_le hM) (H := G) (k := k)
    (fun i hi => (hH i hi).mono (max_le hu (Nat.mul_le_mul_left _ hm)) le_rfl le_rfl)
  refine he.mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_
    (add_le_add le_rfl (size_bounds k hM hz).1) _) (by positivity))
  have := zero_lt_one.trans_le hM
  unfold Marginal.Correction.base
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Exterior
end
