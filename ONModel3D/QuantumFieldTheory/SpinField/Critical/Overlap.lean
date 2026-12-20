module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.TorusMode

/-! Overlap ratios for the cubic Fejér approximants to the lattice
spectral measure in infrared/sharpness/extension.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter
open scoped Topology

def sampleBox (n : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Ico (0:ℤ) (n:ℤ)

def overlapping (S : Finset Site) (z : Site) : Finset Site :=
  S.filter fun x => z + x ∈ S

theorem sampleBox_card (n : ℕ) : (sampleBox n).card = n^3 := by
  simp [sampleBox,Fintype.card_piFinset,Int.card_Ico]

theorem overlapping_card (n : ℕ) (z : Site) :
    (overlapping (sampleBox n) z).card = ∏ i, (n - (z i).natAbs) := by
  have he : overlapping (sampleBox n) z =
      Fintype.piFinset (fun i => Finset.Ico (max 0 (-(z i))) (min (n:ℤ) (n-z i))) := by
    ext x
    simp only [overlapping,Finset.mem_filter,sampleBox,Fintype.mem_piFinset,Finset.mem_Ico,
      Pi.add_apply, max_le_iff,lt_min_iff]
    constructor
    · rintro ⟨h,k⟩ i
      specialize h i
      specialize k i
      omega
    · intro h
      constructor <;> intro i <;> specialize h i <;> omega
  rw [he,Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Int.card_Ico]
  omega

theorem overlap_ratio_limit (z : Site) :
    Tendsto (fun n => ((overlapping (sampleBox (n+1)) z).card : ℝ) /
      ((sampleBox (n+1)).card : ℝ)) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => ((n+1 : ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h (i : Fin 3) :
      Tendsto (fun n : ℕ => ((n+1 - (z i).natAbs : ℕ) : ℝ) / ((n+1 : ℕ) : ℝ))
        atTop (𝓝 1) := by
    have hlim := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      ((tendsto_const_nhds (x := ((z i).natAbs:ℝ))).div_atTop ht)
    rw [sub_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop (z i).natAbs] with n hn
    rw [Nat.cast_sub (by omega),sub_div,div_self (by positivity)]
  have hlim := tendsto_finsetProd Finset.univ (fun i _ => h i)
  simpa only [Finset.prod_const_one, Finset.prod_div_distrib, Fin.prod_const,
    overlapping_card, sampleBox_card,Nat.cast_prod,Nat.cast_pow] using hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
