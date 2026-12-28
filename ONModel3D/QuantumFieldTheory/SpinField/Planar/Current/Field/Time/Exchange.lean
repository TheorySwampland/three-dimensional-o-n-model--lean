module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Input
import Mathlib.Tactic.Linarith

/-! Exchange a physical endpoint with a field endpoint before the
first arrival. All terms use the same starting radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

open NonGaussian Bridge
open Scaling.Thermal.Length
open Trail (Radius line)
open Time.Weak (point point_nonneg)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {f : I → ℝ} (hf : 0 ≤ f) {u : ℝ}

/-- The two physical lines can be estimated after erasing the field.
The three legs may coincide, and no positive leg mass is required. -/
theorem physical (q : Radius I) (hu : 0 < u) (hu' : u ≤ 1) (x z i : I) :
    let W := attach G hf
    let Q := Source.table q.val u
    let m := fun j => Bridge.response W Q (some j) none
    let p := fun j => point W Q (some j) none (some i)
    (Bridge.response G q.val i z - m i * m z / u) * p x ≤
      m i * pairResponse G q.val x z i + 2 * Bridge.response G q.val x i * p z := by
  intro W Q m p
  let Z := partition G hf u
  have hz : 0 < Z q := partition_pos G hf u q
  have ht := mul_le_mul_of_nonneg_left (routed G hf q hu.le i x z) hu.le
  rw [mul_left_comm u,marked_eq G hf hu hu',mul_left_comm u 2,mul_add,
    ← mul_assoc u,field_eq G hf hu.le,mul_left_comm u,marked_eq G hf hu hu'] at ht
  have h : line G z i Z q * p x ≤
      2 * (m i * line G x i (line G z i Z) q + line G x i Z q * p z) := by
    apply le_of_mul_le_mul_left _ hz
    unfold Z p m Q W
    linarith only [ht]
  have hm : 0 ≤ m i := response_nonneg ..
  have hp (j : I) : 0 ≤ p j := point_nonneg ..
  apply le_of_mul_le_mul_left _ hz
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (direct_lower G hf hu q z i) (hp x)).trans (h.trans ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (pair_upper G hf hu.le q x z i) hm)
    (mul_le_mul_of_nonneg_right (line_upper G hf hu.le q x i) (hp z))) zero_le_two).trans_eq ?_
  unfold Z
  ring

/-- The uniform constant in the local weak-field estimate. -/
theorem triangle : Time.Weak.ExchangeAt := by
  intro I E _ _ _ G S h hh q u hq hq' hu hu' x z i _ _
  let f := Scaling.Thermal.Ring.Patch.field S h
  have hf : 0 ≤ f := fun _ => ite_nonneg hh le_rfl
  have ht := physical G hf ⟨q,hq,hq'⟩ hu hu' x z i
  refine ht.trans ?_
  let W := attach G hf
  let Q := Source.table q u
  have h₁ := mul_nonneg (response_nonneg W Q (some i) none) (pairResponse_nonneg G hq x z i)
  have h₂ := mul_nonneg (response_nonneg G q x i) (point_nonneg W Q (some z) none (some i))
  change Bridge.response W Q (some i) none * pairResponse G q x z i +
      2 * Bridge.response G q x i * point W Q (some z) none (some i) ≤
    8 * (Bridge.response W Q (some i) none * pairResponse G q x z i +
      Bridge.response G q x i * point W Q (some z) none (some i))
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange
