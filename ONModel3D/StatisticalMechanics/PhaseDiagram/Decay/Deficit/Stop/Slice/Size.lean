module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Panel
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Spread

/-! The extra top-order cuts still have a polynomial bound in that order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open Finset

variable {s w A : ℝ} {R K m J : ℕ}

theorem site_count : Fintype.card ↥(slab s w R) ≤ (2*R+1)^3 := by
  rw [Fintype.card_coe,← Cumulant.Model.card_cube]
  exact card_le_card fun x hx => Fintype.mem_piFinset.mpr fun i =>
    mem_Icc.mpr ((mem_slab.mp hx).1 i)

theorem count_real (hR : 0 < R) : (Fintype.card ↥(slab s w R):ℝ) ≤ 27*(R:ℝ)^3 := by
  have h₁ : (Fintype.card ↥(slab s w R):ℝ) ≤ (2*(R:ℝ)+1)^3 := by exact_mod_cast site_count
  have h₂ : 2*(R:ℝ)+1 ≤ 3*(R:ℝ) := by linarith [show (1:ℝ) ≤ R by exact_mod_cast hR]
  exact h₁.trans ((pow_le_pow_left₀ (by positivity) h₂ 3).trans_eq (by ring))

/-- The cuts needed to maintain survival at the top order. -/
def extra {V : Type} [DecidableEq V] (site : Fin K → V) (m J r : ℕ) : Mesh K :=
  ⟨if r = J then fine site m J else ∅⟩

theorem cut_count (site : Fin K → ↥(slab s w R)) (hR : 0 < R) (hA : 0 ≤ A)
    (hJ : J = lastOrder A R) (hm : 2*J ≤ m) (hK : K = Fintype.card ↥(slab s w R) * m)
    {r : ℕ} (hr : 2 ≤ r) :
    ((extra site m J r).starts.card:ℝ) ≤ (r:ℝ)^(3*A+12) := by
  have hr₀ : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hr' : (1:ℝ) ≤ r := by linarith
  refine (Nat.cast_le.mpr (extra site m J r).count).trans ?_
  rw [extra]
  split_ifs with h
  · subst r
    have hf : ((fine site m J).card:ℝ) ≤
        Fintype.card ↥(slab s w R) * (4*(J:ℝ)+1) + 2 := by
      exact_mod_cast fine_count site (show 0 < J by omega) hm hK
    have ht := Terminal.last_ge hA hJ.ge
    have hh := (count_real (s := s) (w := w) hR).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 3) (by norm_num))
    have hu := mul_le_mul hh (show 4*(J:ℝ)+1 ≤ 5*J by linarith)
      (by positivity) (by positivity)
    have h₁ := Real.one_le_rpow hr' (by linarith : 0 ≤ A+1)
    have h₂ := mul_le_mul (one_le_pow₀ (n := 3) h₁) hr' zero_le_one (by positivity)
    have h₃ : (138:ℝ) ≤ (J:ℝ)^8 := by
      exact le_trans (by norm_num : (138:ℝ) ≤ 2^8) (pow_le_pow_left₀ (by norm_num) hr₀ _)
    have h₄ : (J:ℝ)^(3*A+12) = (J:ℝ)^8 * (((J:ℝ)^(A+1))^3 * J) := by
      rw [show 3*A+12 = 8 + ((A+1)*3+1) by ring,Real.rpow_add (by positivity),
        Real.rpow_add (by positivity),Real.rpow_mul (by positivity),Real.rpow_one]
      norm_num
    simp only [Nat.cast_add,Nat.cast_one,h₄]
    linarith only [hf,hu,h₂,mul_le_mul_of_nonneg_right h₃
      (show 0 ≤ ((J:ℝ)^(A+1))^3 * J by positivity)]
  · simp only [card_empty,zero_add,Nat.cast_one]
    exact Real.one_le_rpow hr' (by linarith)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
