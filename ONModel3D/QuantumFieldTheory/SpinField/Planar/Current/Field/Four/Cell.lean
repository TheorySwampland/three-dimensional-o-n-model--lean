module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Scale

/-! Cells of side six times the dyadic radius contain the calibration
window. The induction below allows an arbitrary subset of each cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four

open NonGaussian Threshold Qualification
open IntegerCharge.Growth.History (State)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {ν : State} {B K C : ℝ} {i j k : ℕ} {F : Finset Site} {o : Site}

def Fits (F : Finset Site) (o : Site) (i : ℕ) := F ⊆ Encounter.cube o (3*(2*2^i))

theorem fits_box (j : ℕ) :
    Fits (box (2*2^j)) (fun _ => -((2*2^j:ℕ):ℤ)) j := by
  intro x hx
  rw [Encounter.mem_cube]
  intro a
  have hv := (box_mem_iff x _).mp hx a
  have hp : 0 < (2:ℕ)^j := by positivity
  omega

theorem Fits.volume (hf : Fits F o i) : (F.card:ℝ) ≤ 216 * ((2:ℝ)^i)^3 := by
  refine (Nat.cast_le.mpr (Finset.card_le_card hf)).trans_eq ?_
  rw [Encounter.cube_card]
  push_cast
  ring

theorem Fits.subdivision (hf : Fits F o (i+k)) :
    F ⊆ Encounter.cube o (3*(2^(k+1)*2^i)) := by
  rw [pow_succ',mul_assoc,← pow_add,add_comm k]
  exact hf

theorem fits_child (F : Finset Site) (o : Site) (i : ℕ) (z : Fin 3 → Fin k) :
    Fits (NearLeg.window F o (2^i) z) (NearLeg.corner o (2^i) z) i := by
  intro x hx
  have he := Encounter.mem_cube.mp (Finset.mem_inter.mp hx).2
  exact Encounter.mem_cube.mpr fun j => ⟨(he j).1,by have := (he j).2; omega⟩

def initial (ν : State) (k : ℕ) := 2 * 216^4 / (amplitude ν (2^k))^4

theorem small (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (hi : i ≤ k)
    (hf : Fits F o i) :
    2 * (F.card:ℝ)^4 ≤ initial ν k * scale ν B i ^ 4 := by
  have hp := amplitude_pos hν (2^k)
  have ht : amplitude ν (2^k) ≤ price ν B i :=
    (Real.sqrt_le_sqrt (Charge.axial_antitone hν (Nat.pow_le_pow_right (by decide) hi))).trans
      (le_mul_of_one_le_left (amplitude_pos hν _).le hB)
  have hm : (2:ℝ) * 216^4 ≤ initial ν k * price ν B i ^ 4 := by
    unfold initial
    exact le_trans (div_mul_cancel₀ _ (pow_pos hp 4).ne').ge
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht 4) (by positivity))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hf.volume 4)
    zero_le_two).trans ?_
  rw [mul_pow,← mul_assoc,scale,mul_pow,mul_left_comm (initial ν k),mul_comm _ (initial ν k * _)]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

def separatedCost (K : ℝ) := (2:ℝ)^4 * 216^4 * (48 * (2*K))

theorem large (hK : 0 < K) (hf : Fits F o i) (ν : State) (B : ℝ) :
    2^4 * ((F.card:ℝ)^4 * (48 * (2 * (K * price ν B i ^ 4)))) ≤
      separatedCost K * scale ν B i ^ 4 := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hf.volume 4) (by positivity)) (by positivity)).trans_eq ?_
  unfold separatedCost scale
  ring

theorem children (g : (Fin 3 → Fin (3*2^(k+1))) → ℝ)
    (hg : ∀ z, g z ≤ C * scale ν B i ^ 4) (hC : 0 < C)
    (ht : cost k * scale ν B i ^ 4 ≤ 1/2 * scale ν B (i+k) ^ 4) :
    8^4 * ∑ z, g z ≤ (C/2) * scale ν B (i+k) ^ 4 := by
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_card_nsmul _ _ _ fun z _ => hg z)
    (by positivity : (0:ℝ) ≤ 8^4)).trans ?_
  rw [nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  have hl := mul_le_mul_of_nonneg_left ht hC.le
  unfold cost at hl
  linarith only [hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four
end
