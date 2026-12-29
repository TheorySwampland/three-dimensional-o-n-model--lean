module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Column.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Multiply.Formal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Placement.Estimate
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The constant part of the correction is the identity. In each
finite jet its binomial expansion contains only bounded powers of
the positive-order part. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Frame

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Local.Control (size_smul)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Band.Path (amount amount_nonneg pathRate)
open UniqueCFT.Rigidity.Arc (Jet)
open Module MvPowerSeries Finset
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} (z : Frame s T d)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "I" => Band.EnergyIndex v T d
local notation "Degree" => Fin r →₀ ℕ

private def deviation : Matrix I I R := z.correction - 1

private theorem deviation_zero (i j : I) : constantCoeff (deviation z i j) = 0 := by
  have h : constantCoeff.mapMatrix (deviation z) = 0 := by
    rw [deviation, map_sub, z.correction_zero, map_one, sub_self]
  exact congrFun (congrFun h i) j

private theorem degree_split {c : Degree} {a : Degree × Degree} (ha : a ∈ antidiagonal c) :
    a.1.degree + a.2.degree = c.degree := by
  simpa only [map_add] using congrArg Finsupp.degree (HasAntidiagonal.mem_antidiagonal.mp ha)

private theorem coefficient_deviation (t : ℕ) (c : Degree) (hc : c.degree < t) (i j : I) :
    coeff c ((deviation z ^ t) i j) = 0 := by
  induction t generalizing c i j with
  | zero => omega
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, map_sum]
    refine sum_eq_zero fun h _ => ?_
    rw [coeff_mul]
    refine sum_eq_zero fun a ha => ?_
    have hd := degree_split ha
    by_cases hlt : a.1.degree < t
    · rw [ih _ hlt i h, zero_mul]
    · have hz : a.2 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
      rw [hz, coeff_zero_eq_constantCoeff_apply, deviation_zero, mul_zero]

private theorem coeff_mul_low (f g : R) {c : Degree} {t : ℕ} (hc : c.degree < t)
    (hf : ∀ a : Degree, a.degree < t → coeff a f = 0) : coeff c (f*g) = 0 := by
  rw [coeff_mul]
  refine sum_eq_zero fun a ha => ?_
  have hd := degree_split ha
  rw [hf a.1 (by omega), zero_mul]

private theorem coefficient_vector (u : I → R) (t : ℕ) (c : Degree) (hc : c.degree < t) (i : I) :
    coeff c (((deviation z ^ t).mulVec u) i) = 0 := by
  rw [Matrix.mulVec, dotProduct, map_sum]
  exact sum_eq_zero fun j _ => coeff_mul_low _ _ hc fun a ha => coefficient_deviation z t a ha i j

private theorem term_deviation (u : I → R) (t : ℕ) (c : Degree) (hc : c.degree < t) :
    term c (z.synth ((deviation z ^ t).mulVec u)) = 0 := by
  rw [synth_apply, map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [term_smul]
  refine sum_eq_zero fun a ha => ?_
  have hd := degree_split ha
  rw [coefficient_vector z u t a.1 (by omega), zero_smul]

private theorem synth_correction_pow (u : I → R) (n : ℕ) :
    z.synth ((z.correction^n).mulVec u) =
      ∑ t ∈ range (n+1), n.choose t • z.synth ((deviation z ^ t).mulVec u) := by
  have h : z.correction = deviation z + 1 := (sub_add_cancel _ _).symm
  conv_lhs => rw [h]
  rw [(Commute.one_right (deviation z)).add_pow, Matrix.sum_mulVec, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [one_pow, mul_one, ← nsmul_one, mul_smul_comm, mul_one, Matrix.smul_mulVec, map_nsmul]

private theorem amount_const_smul (M k p : ℕ) (a : ℝ) (ha : 0 ≤ a) (x : Test) :
    amount v M k p ((C a : R) • x) = a * amount v M k p x := by
  rw [amount, amount, Finset.mul_sum]
  exact sum_congr rfl fun c _ => by rw [term_C, size_smul, Real.norm_of_nonneg ha]

private theorem amount_nat_smul (M k p t : ℕ) (x : Test) :
    amount v M k p (t • x) = (t:ℝ) * amount v M k p x := by
  rw [amount, amount, Finset.mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, size_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]

private theorem amount_zero (M k p : ℕ) : amount v M k p (0 : Test) = 0 := by
  simpa using amount_nat_smul (v := v) M k p 0 (0 : Test)

set_option maxHeartbeats 650000 in
theorem normalized_amount (M k p : ℕ) (hp : 2 ≤ p) (u : I → R) :
    ∃ N : ℕ, ∃ B ≥ (0:ℝ), ∀ n,
      amount v M k p (z.normalized n u) ≤ B * pathRate m (-d) N n := by
  let D := (Jet.box (Fin r) M).sup Finsupp.degree
  let X (t : ℕ) := z.synth ((deviation z ^ t).mulVec u)
  let B := ∑ t ∈ range (D+1), amount v M k p (X t)
  refine ⟨D,B,sum_nonneg (fun _ _ => amount_nonneg ..),?_⟩
  intro n
  let G := ∑ t ∈ range (min n D+1), n.choose t • X t
  let a := ((width m:ℝ)^d)^n
  have ha : 0 ≤ a := pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _
  have hjet (c : Degree) (hc : c ∈ Jet.box (Fin r) M) :
      term c (z.normalized n u) = term c ((C a : R) • G) := by
    rw [normalized, term_C, term_C, synth_correction_pow]
    apply congrArg (a • ·)
    unfold G X
    rw [map_sum, map_sum]
    symm
    refine sum_subset (range_mono (Nat.succ_le_succ (min_le_left ..))) fun t ht ht' => ?_
    have htn : t ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ht)
    have hDt : D < t := by
      by_contra! h
      exact ht' (mem_range.mpr (Nat.lt_succ_of_le (le_min htn h)))
    have hct : c.degree < t := (Finset.le_sup hc : c.degree ≤ D).trans_lt hDt
    rw [map_nsmul, term_deviation z u t c hct, nsmul_zero]
  have heq : amount v M k p (z.normalized n u) = amount v M k p ((C a : R) • G) := by
    rw [amount, amount]
    exact sum_congr rfl fun c hc => by rw [hjet c hc]
  have hG : amount v M k p G ≤ (n+1:ℝ)^D * B := by
    unfold G B
    rw [Finset.mul_sum]
    refine (Finset.le_sum_of_subadditive (amount v M k p) (by rw [amount_zero])
      (Product.amount_add v M k hp) _ _).trans ?_
    refine (sum_le_sum fun t ht => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (min_le_right ..)))
        (fun _ _ _ => mul_nonneg (by positivity) (amount_nonneg ..)))
    have htD : t ≤ D := (Nat.lt_succ_iff.mp (mem_range.mp ht)).trans (min_le_right ..)
    have hchoose : (n.choose t : ℝ) ≤ (n+1:ℝ)^D := calc
      _ ≤ (n:ℝ)^t := by exact_mod_cast Nat.choose_le_pow n t
      _ ≤ (n+1:ℝ)^t :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) _
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) htD
    rw [amount_nat_smul]
    exact mul_le_mul_of_nonneg_right hchoose (amount_nonneg ..)
  rw [heq, amount_const_smul M k p a ha, pathRate, neg_neg]
  exact (mul_le_mul_of_nonneg_left hG ha).trans_eq (by unfold a; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Frame
end
