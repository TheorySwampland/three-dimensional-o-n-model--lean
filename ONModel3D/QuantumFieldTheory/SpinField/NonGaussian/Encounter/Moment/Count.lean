module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Recursion.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Scale.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Across

/-! Sum the one-site and prescribed tuple estimates on the very same
marked sample. The order constraint and the four exterior labels enter
the indicators before summation over the parent cube. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter

open MeasureTheory Dipole
open scoped Classical

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {R m L l r : ℕ}
  {W : (Sample → ℝ) →ₗ[ℝ] ℝ} {ε C K : ℝ}

theorem count_eq (D : Finset Site) : count D = ∑ x ∈ D, visit x := by
  funext s
  rw [Finset.sum_apply]
  simp only [count,visit,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  exact congrArg Finset.card (by ext x; simp [and_comm])

theorem tuples_eq (D : Finset Site) (m l : ℕ) :
    tuples D m l = ∑ t ∈ Fintype.piFinset (fun _ : Fin m => D), chain l t := by
  funext s
  rw [Finset.sum_apply]
  simp only [tuples,tupleCount,chain,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  apply congrArg Finset.card
  ext t
  simp only [Finset.mem_filter,Fintype.mem_piFinset,Finset.mem_inter,forall_and]
  tauto

theorem count_cube_le (hν : IsFreeBoundaryState β ν) (hR : 1 ≤ R) (hk : 0 < K)
    (h : ∀ x ∈ box R, W (visit x) ≤ K * harmonic ν R) (o : Site) (r : ℕ) :
    W (count (cube o r ∩ box R)) ≤ K * ((r:ℝ)/R)^3 * Charge.mass ν R := by
  rw [count_eq,map_sum]
  have hm := harmonic_pos hν R
  have hp := Charge.mass_pos hν R
  have hc : ((cube o r ∩ box R).card:ℝ) ≤ (r:ℝ)^3 := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans_eq (cube_card o r)
  have hv : (R:ℝ)^3 ≤ (box R).card := by
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ R) 3).trans
      (Critical.succ_cube_le_card_box R)
  have hR' : 0 < R := hR
  refine (Finset.sum_le_card_nsmul _ _ _ fun x hx => h x (Finset.mem_inter.mp hx).2).trans ?_
  rw [nsmul_eq_mul]
  have hb : harmonic ν R ≤ Charge.mass ν R / (R:ℝ)^3 :=
    div_le_div_of_nonneg_left hp.le (by positivity) hv
  exact (mul_le_mul hc (mul_le_mul_of_nonneg_left hb hk.le) (by positivity)
    (by positivity)).trans_eq (by rw [div_pow]; ring)

theorem tuples_cube_le (hν : IsFreeBoundaryState β ν)
    (hc : ScaleChoice ε m L) (hC : 1 ≤ C) (hreg : Charge.Regular (Charge.mass ν) ε C R)
    (hk : 0 < K) (hl : 1 ≤ l) (hr : L*l ≤ R)
    (h : ∀ t : Fin m → Site, (∀ i, t i ∈ box R) →
      W (chain l t) ≤ K * harmonic ν (radius l)^m * (magnetic ν (radius l)/magnetic ν R)^2)
    (o : Site) :
    W (tuples (cube o (L*l) ∩ box R) m l) ≤
      K * scaleCost m L * (((L*l:ℕ):ℝ)/R)^3 * Charge.mass ν R *
        volumeScale (Charge.mass ν) ε C R (L*l) ^ (m-1) := by
  let D := cube o (L*l) ∩ box R
  have hi (t : Fin m → Site) (ht : t ∈ Fintype.piFinset (fun _ : Fin m => D)) :
      ∀ i, t i ∈ box R := fun i => (Finset.mem_inter.mp (Fintype.mem_piFinset.mp ht i)).2
  have hd : ((Fintype.piFinset (fun _ : Fin m => D)).card:ℝ) ≤ (((L*l:ℕ):ℝ)^3)^m := by
    simp only [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    have hcard : D.card ≤ (L*l)^3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans_eq (cube_card _ _)
    exact_mod_cast Nat.pow_le_pow_left hcard m
  have hs := hc.bound hC (Threshold.one_le_boxSum hν) (Charge.one_le_mass hν)
    (Threshold.boxSum_mono hν) (Charge.mass_mono hν) hreg hl hr
  rw [tuples_eq,map_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ fun t ht => h t (hi t ht)).trans ?_
  rw [nsmul_eq_mul]
  have hm := harmonic_pos hν (radius l)
  refine (mul_le_mul_of_nonneg_right hd (by positivity)).trans ?_
  simp only [Dipole.harmonic,magnetic]
  convert mul_le_mul_of_nonneg_left hs hk.le using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter
