module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Ratio
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The shared exceptional set on a logarithmic window has arbitrary power
decay under both laws. The spatial cost may absorb a small exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet

open Asymptotics Filter Finset
open scoped Topology

open Real

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {P : ι → Pair}
    {ε C : ℝ} {M u : ℕ}

/-- The exponential loss on the value of a local moment consumes only
half the slack in the logarithmic threshold. -/
private theorem split_cost {a : ℝ} (ha : 0 < a) (C ε : ℝ) :
    C * a * exp (ε/2 * (1-log a)) =
      (a ^ (1-ε) / 4) * (4*C*exp (ε/2)) * a ^ (ε/2) := by
  have he : a * exp (ε/2 * (1-log a)) =
      a ^ (1-ε) * exp (ε/2) * a ^ (ε/2) := by
    rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos ha, ← Real.exp_add, ← Real.exp_add]
    conv_lhs => lhs; rw [← Real.exp_log ha]
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  rw [mul_assoc C, he]
  ring

theorem Pair.power_bound (P : Pair) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hC : 0 ≤ C) (hε : ε ≤ 1) (hu : M ≤ ε / 2 * (u:ℝ))
    (hm : P.moment u ≤ (C * a * exp (ε/2 * (1-log a))) ^ u) :
    P.mass (a ^ (1-ε)) ≤ 2 * (4*C*exp (ε/2)) ^ u * a ^ M := by
  have ht : 0 < a ^ (1-ε) := Real.rpow_pos_of_pos ha _
  have ht' := Real.rpow_le_one ha.le ha' (sub_nonneg.mpr hε)
  have hp : (a ^ (ε/2)) ^ u ≤ a ^ M := by
    rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_natCast a M]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha' hu
  apply le_of_mul_le_mul_left _ (pow_pos (div_pos ht (by norm_num : (0:ℝ) < 4)) u)
  refine (P.mass_bound ht.le ht' u).trans
    ((mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  rw [split_cost ha C ε, mul_pow, mul_pow]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hp (by positivity)) (by norm_num)) ?_
  exact le_of_eq (by ring)

/-- The moment order is fixed before the window growth rate. -/
def LocalMoments (l : Filter ι) (a : ι → ℝ) (P : ι → Pair) : Prop :=
  ∀ u : ℕ, 2 ≤ u → ∀ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
    (P s).moment u ≤ (C * a s * exp (δ * window a s)) ^ u

theorem LocalMoments.exceptional (hm : LocalMoments l a P) (ha : PositiveScale l a)
    (hε : 0 < ε) (hε' : ε ≤ 1) (M : ℕ) :
    ∀ᶠ s in l, (P s).mass (a s ^ (1-ε)) ≤ a s ^ M := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hε)
  obtain ⟨u, hu, hpow⟩ := ((eventually_ge_atTop 2).and
    (ht.eventually_ge_atTop ((M+1:ℕ):ℝ))).exists
  obtain ⟨C, hc, he⟩ := hm u hu (ε/2) (half_pos hε)
  let B := 2 * (4*C*exp (ε/2)) ^ u
  have hb : 0 < B := by unfold B; positivity
  filter_upwards [ha.pos, ha.zero.eventually_le_const zero_lt_one, he,
    ha.zero.eventually_le_const (inv_pos.mpr hb)] with s hs hx hr hl
  refine ((P s).power_bound hs hx hc.le hε' hpow hr).trans ?_
  change B * a s ^ (M+1) ≤ a s ^ M
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg hs.le _)
    ((mul_le_mul_of_nonneg_left hl hb.le).trans_eq (mul_inv_cancel₀ hb.ne'))

/-- Deduce the moment hypothesis from the strong distance at any layer
of the logarithmic window. The factor b accounts for the spatial weight
of the chosen finite record. -/
theorem Envelope.local_moment {L : ℝ} (hL : 0 < L)
    {b : ι → ℝ} {j : ι → ℤ} {d : ι → ℤ → ℝ}
    (ha : PositiveScale l a)
    (h : Envelope l (fun s => L * window a s) a d)
    (hj : ∀ᶠ s in l, ((j s).natAbs:ℝ) ≤ L * window a s)
    (hb : ∀ δ > (0:ℝ), ∀ᶠ s in l, b s ≤ exp (δ * window a s))
    (hd : ∀ᶠ s in l, 0 ≤ d s (j s) ∧ 0 ≤ b s ∧
      (P s).moment u ≤ (b s * d s (j s)) ^ u)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > (0:ℝ), ∀ᶠ s in l,
      (P s).moment u ≤ (C * a s * exp (δ * window a s)) ^ u := by
  obtain ⟨C, hc, he⟩ := h _ (div_pos (half_pos hδ) hL)
  refine ⟨C, hc, ?_⟩
  filter_upwards [ha.pos, hj, he, hb _ (half_pos hδ), hd] with s hs hi hh hu hm
  refine hm.2.2.trans (pow_le_pow_left₀ (mul_nonneg hm.2.1 hm.1) ?_ _)
  have ht := mul_le_mul_of_nonneg_left hi (div_pos (half_pos hδ) hL).le
  rw [← mul_assoc, div_mul_cancel₀ _ hL.ne'] at ht
  have hl := (hh _ hi).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ht) (mul_nonneg hc.le hs.le))
  refine (mul_le_mul hu hl hm.1 (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add, ← add_mul, add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet
