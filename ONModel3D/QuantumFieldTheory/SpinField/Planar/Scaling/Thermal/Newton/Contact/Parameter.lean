module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Contact.Retain

/-! Select both endpoint margins once. The temperature-dependent
denominator of the macroscopic meeting is the actual axial value
in that row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open Critical Filter StatisticalMechanics.PhaseDiagram Record.Contact
open NonGaussian (betaChi)
open scoped ENNReal

variable {ε c D K : ℝ} {N L B k j i : ℕ} {V : Annulus}

/-- A common one-root test, on the same mass window as the two ends. -/
def Roots (D K : ℝ) (L : ℕ) : Prop :=
  ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i : ℕ,
    (2 : ℝ)^i * m β ≤ D → ∀ᶠ N in atTop, Linear.Root (in_band hb).1.le K N L i

def coefficient (ε : ℝ) := (ε / 4) / (27 ^ 2 * pointDecayConstant) ^ 2

theorem coefficient_pos (hε : 0 < ε) : 0 < coefficient ε := by
  have hp := pointDecayConstant_pos
  unfold coefficient
  positivity

private theorem axial_bound (b : Band) (j : ℕ) :
    ((window j).card : ℝ) * g b j ≤ (27 ^ 2 * pointDecayConstant) * full b j := by
  let R : ℕ := 2 ^ j
  have hr : 1 ≤ R := one_le_pow₀ one_le_two
  have hR : 0 < (R : ℝ) := Nat.cast_pos.mpr hr
  have hc : ((box R).card : ℝ) ≤ 27 * (R : ℝ)^3 := by
    have hm : (1 : ℝ) ≤ R := by exact_mod_cast hr
    rw [Pressure.box_card]
    push_cast
    exact (pow_le_pow_left₀ (by positivity)
      (show 2 * (R : ℝ) + 1 ≤ 3 * R by linarith) 3).trans_eq (by ring)
  have hs := free_regular (in_band b.property)
  have hu : g b j ≤ pointDecayConstant * (X b R / (R : ℝ)^3) := Record.Axis.regular_upper hs hr
  have hp := pointDecayConstant_pos
  rw [window,Finset.card_product,Nat.cast_mul,← sq]
  refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2)
    hu (hs.axial_nonneg _) (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower b j) (by positivity))
  change (27 * (R : ℝ)^3)^2 * _ ≤ (27 ^ 2 * pointDecayConstant) * ((R : ℝ)^3 * X b R)
  exact le_of_eq (by field_simp)

theorem normalized (b : Band) (hε : 0 < ε)
    (hr : ε / 4 * full b j ^ 2 ≤ (pair (nonneg b) j (crossing V j (N := N))).toReal) :
    coefficient ε * g b j ^ 2 ≤ mean (nonneg b) j (crossing V j (N := N)) := by
  have hc : 0 < ((window j).card : ℝ) := by
    rw [window,Finset.card_product,Pressure.box_card]
    positivity
  have hp := pointDecayConstant_pos
  have hg : 0 < g b j := free_axial_pos (in_band b.property).1 _
  rw [mean,le_div_iff₀ (sq_pos_of_pos hc)]
  refine le_trans ?_ hr
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hc hg).le (axial_bound b j) 2) (coefficient_pos hε).le
  rw [mul_assoc,← mul_pow,mul_comm (g b j)]
  refine he.trans_eq ?_
  unfold coefficient
  field_simp

theorem parameter (c K : ℝ) (J B : ℕ) (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ (V : Annulus) (k : ℕ), J ≤ V.L ∧ k ≤ V.L ∧ 0 < V.a ∧
      (V.C : ℝ) + 1 ≤ V.A - V.a ∧ 2 ≤ V.C ∧ 3 * B ≤ 2^k ∧
      farConstant / V.C ≤ ε / 48 ∧ nearConstant c K B / 2^k ≤ ε / 48 ∧
      ∀ i : ℕ, 2 * V.a * 2^(i+k) ≤ (↑(B * 2^i : ℕ) : ℝ) := by
  have he : 0 < ε / 48 := by positivity
  obtain ⟨C,hC⟩ := exists_nat_gt (max 2 (farConstant / (ε/48)))
  have hC' : 2 ≤ C := by exact_mod_cast ((le_max_left ..).trans hC.le : (2:ℝ) ≤ C)
  have hf := (div_le_iff₀' he).mp ((le_max_right ..).trans hC.le)
  have hf' : farConstant / C ≤ ε/48 := (div_le_iff₀ (by positivity)).mpr hf
  obtain ⟨k,hk,hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2)).eventually
    (eventually_ge_atTop (3*B))).and ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually
      (eventually_ge_atTop (nearConstant c K B / (ε/48))))).exists
  have hn' := (div_le_iff₀' he).mp hn
  let a : ℝ := 1 / 2^(k+1)
  have ha : 0 < a := by unfold a; positivity
  have hm : 1 ≤ a * 2^max J (k+1) := by
    rw [show a = 1 / 2^(k+1) from rfl,div_mul_eq_mul_div,one_mul,one_le_div (by positivity)]
    exact pow_le_pow_right₀ one_le_two (le_max_right ..)
  refine ⟨⟨C,a,C+1+a,max J (k+1),hm⟩, k, le_max_left ..,
    (Nat.le_succ k).trans (le_max_right ..),ha,?_,hC',hk,hf',
    (div_le_iff₀ (by positivity)).mpr hn',?_⟩
  · exact (add_sub_cancel_right ((C:ℝ)+1) a).symm.le
  · intro i
    change 2 * a * 2^(i+k) ≤ _
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity : 0 ≤ (2:ℝ)^i)
      (show (1:ℝ) ≤ B by exact_mod_cast hB))
    unfold a
    rw [pow_add,pow_succ]
    exact le_of_eq (by field_simp; rw [pow_add,mul_comm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
end
