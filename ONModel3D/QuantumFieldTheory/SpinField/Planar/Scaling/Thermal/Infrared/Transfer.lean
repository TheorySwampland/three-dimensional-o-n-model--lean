module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Line
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Fixed-ratio wall control for Ir4 (6) via the magnetic transfer of
Ir8 (5), (10), (11). The free wall is compared with the full law at a
smaller radius. The full-law contribution pays the singlet energy and
the remaining term pays the larger exponent `4 * Δ`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

/-- Uniform bound on the starting wall and its outward comparisons. -/
def WallBound (m : ℝ → ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ r, 1 ≤ r → ∀ s, r ≤ s → 0 ≤ m r s ∧ m r s ≤ D

/-- Upper limit of the wall prediction in a fixed magnification row. -/
def level (m : ℝ → ℝ → ℝ) (S : ℕ → ℝ) (j : ℕ) :=
  limsup (fun i => m (S i) (2^j * S i)) atTop

/-- The inner wall at step `j` is separated from the outer one by a
large but fixed factor `2^b`. In the full law, Ir8 (10) only needs the
lower endpoint of the entire magnetic vector. -/
def Transfer (P : FieldLaw 2) (G d : ℝ → ℝ) (m : ℝ → ℝ → ℝ) (α : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∃ n : ℕ, ∀ (S : ℕ → ℝ) (Q : FieldLaw 2) (Δ e : ℝ),
    Limit P G d S Q Δ e → e + 4 * α ≤ 4 * Δ ∧
    ∀ j b : ℕ, n ≤ b → level m S (j+b) ≤
      C * ((2:ℝ)^j)^(-e) + C * ((2:ℝ)^b)^(-(4*Δ)) * level m S j

variable {P Q : FieldLaw 2} {G d : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {S : ℕ → ℝ}
  {α Δ e C D : ℝ}

theorem WallBound.row (h : WallBound m D) (hS : Tendsto S atTop atTop) (j : ℕ) :
    ∀ᶠ i in atTop, 0 ≤ m (S i) (2^j * S i) ∧ m (S i) (2^j * S i) ≤ D := by
  filter_upwards [hS.eventually (eventually_ge_atTop 1)] with i hi
  exact h _ hi _ (le_mul_of_one_le_left (zero_le_one.trans hi) (one_le_pow₀ one_le_two))

theorem WallBound.level_bounds (h : WallBound m D) (hS : Tendsto S atTop atTop) (j : ℕ) :
    0 ≤ level m S j ∧ level m S j ≤ D := by
  have hl := (h.row hS j).mono fun _ hi => hi.1
  have hu := (h.row hS j).mono fun _ hi => hi.2
  have hb := isBoundedUnder_of_eventually_le hu
  exact ⟨le_limsup_of_le hb (fun _ hx => (hl.and hx).exists.elim fun _ hx => hx.1.trans hx.2),
    limsup_le_of_le (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le hu⟩

theorem Limit.energy_le (h : Limit P G d S Q Δ e) (hd : ∀ s, 1 ≤ s → d s ≤ 11/4) :
    e ≤ 11/4 := by
  refine le_of_tendsto h.energy.current ?_
  filter_upwards [h.large.eventually (eventually_ge_atTop 1)] with i hi
  exact hd _ hi

private theorem reweight {j b : ℕ} {M N : ℝ}
    (hu : N ≤ C * ((2:ℝ)^j)^(-e) + C * ((2:ℝ)^b)^(-(4*Δ)) * M) :
    ((2:ℝ)^(j+b))^e * N ≤
      C * ((2:ℝ)^b)^e + C * ((2:ℝ)^b)^(e - 4*Δ) * (((2:ℝ)^j)^e * M) := by
  refine (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ ((2:ℝ)^(j+b))^e)).trans_eq ?_
  rw [pow_add, Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), Real.rpow_sub (by positivity)]
  field_simp

/-- Normalize every fixed wall by its own limiting singlet power.
Choose the separation using the common gap, then induct on the whole
dyadic chain, including all residue classes below that separation. -/
theorem Transfer.envelope (h : Transfer P G d m α) (hα : 0 < α)
    (hd : ∀ s, 1 ≤ s → d s ≤ 11/4) (hm : WallBound m D) :
    ∃ B > (0 : ℝ), ∀ (S : ℕ → ℝ) (Q : FieldLaw 2) (Δ e : ℝ), Limit P G d S Q Δ e →
      ∀ j : ℕ, ((2:ℝ)^j)^e * level m S j ≤ B := by
  obtain ⟨C, hC, n, ht⟩ := h
  have hz := ((tendsto_rpow_neg_atTop (show 0 < 4*α by positivity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).const_mul C
  rw [mul_zero] at hz
  obtain ⟨b, hb, hnb, hsmall⟩ :=
    ((eventually_gt_atTop (0:ℕ)).and ((eventually_ge_atTop n).and
      (hz.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num)))).exists
  let K := max C D * ((2 : ℝ)^b)^(11/4 : ℝ)
  have hK : 0 < K := mul_pos (lt_max_of_lt_left hC) (by positivity)
  refine ⟨2*K, by positivity, fun S Q Δ e hl j => ?_⟩
  obtain ⟨hgap, hu⟩ := ht S Q Δ e hl
  have he := hl.energy_le hd
  have hpow (i : ℕ) (hi : i ≤ b) : ((2 : ℝ)^i)^e ≤ ((2 : ℝ)^b)^(11/4 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) he).trans
      (Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ one_le_two hi) (by norm_num))
  have hhalf : C * ((2:ℝ)^b)^(e - 4*Δ) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (one_le_pow₀ one_le_two) (show e - 4*Δ ≤ -(4*α) by linarith)) hC.le).trans hsmall.le
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_or_ge j b with hj | hj
    · obtain ⟨_, hm'⟩ := hm.level_bounds hl.large j
      rw [mul_comm]
      have hle : level m S j * ((2:ℝ)^j)^e ≤ K :=
        mul_le_mul (hm'.trans (le_max_right ..)) (hpow j hj.le) (by positivity)
          (hC.le.trans (le_max_left ..))
      linarith only [hle, hK]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      have hprev := ih i (Nat.lt_add_of_pos_right hb)
      have hbase : C * ((2:ℝ)^b)^e ≤ K :=
        mul_le_mul (le_max_left ..) (hpow b le_rfl) (by positivity)
          (hC.le.trans (le_max_left ..))
      have hnonneg := mul_nonneg (show 0 ≤ ((2:ℝ)^i)^e by positivity)
        (hm.level_bounds hl.large i).1
      exact (reweight (hu i b hnb)).trans
        ((add_le_add hbase (mul_le_mul hhalf hprev hnonneg (by norm_num))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
