module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Stack

/-! A finite-scale exclusion estimate. The geometric order is the
macroscopic separation, the inner exits, the cluster radius and
finally the radius of the replacement box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Axis
open IntegerCharge.Growth.History (State)

variable {ν : State} {V : Annulus} {N i j k l p r s δ : ℕ} {R L U K ε : ℝ}

theorem suppression (hν : IsFreeBoundaryState betaChi ν)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 ≤ K) (hU : 0 ≤ U) (he : 0 ≤ ε)
    (hij : i + V.L ≤ j) (hd : 10*2^i ≤ δ) (hs : 4*δ ≤ s) (hj : δ ≤ 2^j)
    (hl : 4*(δ:ℝ) < L)
    (ho : Occupation ν V U N j) (ht : ∀ z, Replay ν V K N i j z R)
    (ha : returns ν V N j (6*δ) (L/2) ≤ ε * clock ν j)
    (hb : returns ν V N j (R+10*↑(2^i:ℕ)) δ ≤ ε * clock ν j)
    (hr : Reverse ν V N j ((s:ℝ)/4) L ε) :
    cost ν j (isolated V j s δ (N := N)) * volumeWeight ν i ≤
      constant V U K * ε * volumeWeight ν j := by
  obtain ⟨f,hf,hf',h⟩ := price hν hU ho (space hm hij) (hd.trans hj) hd hs hl ha hb hr
  have hu := stack_upper hν he (hd.trans hj) hf hf' h
  have hb := stack_lower hν hK ht (V.small hij) (by omega)
    (show 2^i ≤ δ by omega) (show 2*2^i ≤ s by omega)
  exact cancel hν hU he (cost_nonneg hν ..)
    (hb.trans (mul_le_mul_of_nonneg_left hu (sq_nonneg K)))

theorem shrink (hkl : k + 2 ≤ l) (hpl : p + 3 ≤ l) (hlr : l + 4 ≤ r) (hrj : r ≤ j) :
    10 * (2:ℕ)^(j-r) ≤ 2^(j-l) ∧ 4 * (2:ℕ)^(j-l) ≤ 2^(j-k) ∧
      4 * (2:ℝ)^(j-l) < 2^(j-p) := by
  constructor
  · refine (Nat.mul_le_mul_right _ (show 10 ≤ 2^4 by decide)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  constructor
  · rw [show 4 = (2:ℕ)^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 4 = (2:ℝ)^2 by norm_num,← pow_add]
  exact pow_lt_pow_right₀ one_lt_two (by omega)

theorem suppression_dyadic {B : ℕ} (hν : IsFreeBoundaryState betaChi ν)
    (hm : 20 ≤ V.a * 2^V.L) (hK : 0 ≤ K) (hU : 0 ≤ U) (he : 0 ≤ ε)
    (hkl : k+2 ≤ l) (hpl : p+3 ≤ l) (hlr : l+4 ≤ r) (hr : V.L ≤ r) (hrj : r ≤ j)
    (ho : Occupation ν V U N j)
    (ht : ∀ z, Replay ν V K N (j-r) j z (B * (2:ℝ)^(j-r)))
    (ha : returns ν V N j (6 * (2:ℝ)^(j-l)) ((2:ℝ)^(j-p)/2) ≤ ε * clock ν j)
    (hb : returns ν V N j ((B+10:ℝ) * 2^(j-r)) ((2:ℝ)^(j-l)) ≤ ε * clock ν j)
    (hq : Reverse ν V N j ((2:ℝ)^(j-k)/4) ((2:ℝ)^(j-p)) ε) :
    apartMass ν V j k l N * volumeWeight ν (j-r) ≤
      constant V U K * ε * volumeWeight ν j := by
  obtain ⟨hd,hs,hl⟩ := shrink hkl hpl hlr hrj
  refine suppression (L := (2:ℝ)^(j-p)) hν hm hK hU he (by omega) hd hs
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)) ?_ ho ht ?_ ?_ ?_
  · simpa using hl
  · simpa using ha
  · simpa only [Nat.cast_pow,Nat.cast_two,add_mul] using hb
  · simpa using hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
