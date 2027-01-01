module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Fold
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

/-! The discount of the lag multiplies the half-discount in the
level operator. Together they remove the compensation of the
physical ladders, including the first term. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Finset

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {S : Family ℕ X (Flow.Seq (Flow.Column X (ι → ℝ)))}
    {D : Family ℕ X (Table.Map (ℕ × (ι × ι)))} {J : ℕ → ℕ}

def lag_sum (k : ℕ) (D : Family ℕ X (Table.Map (ℕ × (ι × ι))))
    (V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))) (J : ℕ → ℕ)
    (s n : ℕ) (x y : X) (a : ι) : ℝ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (J s), ∑ b,
    ((1/2:ℝ)^j * ((1/2:ℝ)^j * D s i (fun _ => x) (j,a,b))) *
      V (j*k+k) s (n-i) (fun _ => x) y b

theorem compensation {κ : Type} (F : Flow.Frame κ) (j : ℕ) :
    (1/2:ℝ)^j * ((1/2:ℝ)^j * F.rung (j+1)) = (F.ratio.val^3)^(j+1) := by
  rw [Flow.Frame.rung_level,← mul_assoc,← mul_pow,mul_inv_cancel₀ (by norm_num),one_pow,one_mul]

theorem lag_entry (d : Table.Map (ℕ × (ι × ι))) (j : ℕ) (a b : ι) :
    Flow.entry a b (level_operator ι j d) = (1/2:ℝ)^j * d (j,a,b) := by
  rw [level_operator,ContinuousLinearMap.comp_apply,Flow.entry_matrix,
    Flow.Frame.level,Flow.pullback_apply]

theorem Packed.arm_entry (he : Packed k V S) (hk : k ≠ 0) (s n : ℕ) (x y : X) (a : ι) :
    arm_sum (level_operator ι) D (track k S 0) J n (s,x) y a = lag_sum k D V J s n x y a := by
  simp only [arm_sum,lag_sum,partial_arm,_root_.sum_apply,Finset.sum_apply,
    ContinuousLinearMap.comp_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  refine (congrArg (fun v : Flow.Column X (ι → ℝ) =>
    level_operator ι j (D s i (fun _ => x)) (v y) a)
    (he.arm hk s (n-i) (fun _ => x) j)).trans ?_
  rw [Flow.apply_eq_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [lag_entry,_root_.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! A scalar remainder uniform over all directions and the finite
row index bounds the full operator. The truncation is made once
per degree and requested accuracy. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Finset

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {S : Family ℕ X (Flow.Seq (Flow.Column X (ι → ℝ)))}
    {D : Family ℕ X (Table.Map (ℕ × (ι × ι)))} {J : ℕ → ℕ}

theorem Packed.finite (he : Packed k V S) (hk : k ≠ 0)
    (h : ∀ n N : ℕ, ∃ J : ℕ → ℕ, ((fun t => (1/2:ℝ)^(J t)) =O[l] fun t => w t ^ N) ∧
      ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (a : ι),
        |V 0 s n (fun _ => x) y a - lag_sum k D V J s n x y a| ≤
          C * ‖w s ^ N * ‖x‖ ^ n‖ * ‖y‖) :
    FiniteArms l w (level_operator ι) D (track k S 0) (current S) := by
  intro n N
  obtain ⟨J,hJ,C,hC,hs⟩ := h n N
  have hl : Tendsto Prod.fst (l ×ˢ (⊤ : Filter X)) l := tendsto_fst
  refine ⟨J,hJ,IsBigO.of_bound C ?_⟩
  filter_upwards [hl.eventually hs] with z hz
  obtain ⟨s,x⟩ := z
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _)) fun y =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC (norm_nonneg _))
      (norm_nonneg y))).mpr fun a => ?_
  rw [_root_.sub_apply,Pi.sub_apply,he.initial,he.arm_entry hk,Real.norm_eq_abs]
  exact hz x y a


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Any sufficiently small exponential growth of a raw lagged
reading leaves half of the block discount for its tail. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network
open scoped Topology
open Real

def lag_rate (k : ℕ) := log 2 / (2 * (k:ℝ))

theorem lag_rate_pos {k : ℕ} (hk : k ≠ 0) : 0 < lag_rate k :=
  div_pos (log_pos (by norm_num)) (mul_pos two_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)))

theorem half_pow (n : ℕ) : (1/2:ℝ)^n = exp (-log 2 * n) := by
  rw [mul_comm,exp_natCast_mul,exp_neg,exp_log two_pos,one_div]

theorem discount_exp {k : ℕ} (hk : k ≠ 0) (i : ℕ) :
    discount k i * exp (lag_rate k * i) ≤ 2 * exp (-lag_rate k * i) := by
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hi : (i:ℝ) ≤ k * ((i/k:ℕ):ℝ) + k := by
    have h : i ≤ k*(i/k)+k := by
      have hu := Nat.mod_lt i (Nat.pos_of_ne_zero hk)
      have he := Nat.div_add_mod i k
      omega
    exact_mod_cast h
  have he : 2 * lag_rate k * (i:ℝ) ≤ log 2 * ((i/k:ℕ):ℝ) + log 2 := by
    unfold lag_rate
    field_simp
    linarith only [hi]
  rw [discount,half_pow,← exp_add]
  conv_rhs => lhs; rw [← exp_log two_pos]
  rw [← exp_add,exp_le_exp]
  linarith only [he]

theorem price_tail {k : ℕ} (hk : k ≠ 0) {i : ℕ} {x C : ℝ} (hC : 0 ≤ C)
    (hx : x ≤ C * exp (lag_rate k * i)) :
    discount k i * x ≤ C * (2 * exp (-lag_rate k * i)) := by
  refine (mul_le_mul_of_nonneg_left hx (discount_pos _ _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (discount_exp hk i) hC


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

/-! Choose one logarithmic cutoff for all entries of the arm
equation. Its discounted tail is smaller than the requested power
of the measured speed. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant Network
open scoped Topology Ring

open Finset

variable {ι X : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {k : ℕ}
    {V : ℕ → Family ℕ X (Flow.Column X (ι → ℝ))}
    {S : Family ℕ X (Flow.Seq (Flow.Column X (ι → ℝ)))}
    {D : Family ℕ X (Table.Map (ℕ × (ι × ι)))} {J : ℕ → ℕ}

theorem geometric_depth (hw : PositiveScale l w) (N : ℕ) :
    ∀ᶠ b in atTop, (fun s => (1/2:ℝ)^(depth w b s)) =O[l] fun s => w s ^ N := by
  simp_rw [half_pow]
  exact hw.decay (J := fun b s => depth w b s) (Real.log_pos (by norm_num : (1:ℝ) < 2))
    (lower_depth w) N

theorem Packed.finite_window (he : Packed k V S) (hk : k ≠ 0) (hw : PositiveScale l w)
    (h : ∀ n N : ℕ, ∀ᶠ b in atTop,
      ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ (x y : X) (a : ι),
        |V 0 s n (fun _ => x) y a - lag_sum k D V (depth w b) s n x y a| ≤
          C * ‖w s ^ N * ‖x‖ ^ n‖ * ‖y‖) :
    FiniteArms l w (level_operator ι) D (track k S 0) (current S) := by
  refine he.finite hk ?_
  intro n N
  obtain ⟨b,hb,hb'⟩ := ((geometric_depth hw N).and (h n N)).exists
  exact ⟨depth w b,hb,hb'⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

end
