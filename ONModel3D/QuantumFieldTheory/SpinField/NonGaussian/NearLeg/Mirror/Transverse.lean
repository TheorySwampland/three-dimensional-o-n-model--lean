module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror.Square
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Reading

/-! In the two-center terminal exchange choose the same transverse
coordinate for both auxiliary points. Each reflected norm then uses
the square case of the pointwise six-leg bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror

open MeasureTheory Dipole Dipole.Reflection
open Dipole.Label (Far)
open Qualification (amplitude)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y : Site} {i t : Fin 3}
    {r : ℕ} {k : ℤ}

def tip (r : ℕ) (t : Fin 3) (x : Site) : Site := x + Pi.single t (r:ℤ)

theorem tip_dist (r : ℕ) (t : Fin 3) (x : Site) : dist (tip r t x) x = r := by
  rw [tip,dist_eq_norm,add_sub_cancel_left,Pi.norm_single,Int.norm_eq_abs,
    Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]

theorem tip_axial (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) (t : Fin 3) (x : Site) :
    twoPoint ν (tip r t x-x) = Threshold.axial ν r := by
  rw [tip,add_sub_cancel_left,Threshold.axial_eq hν]

theorem tip_coord (hit : i ≠ t) (r : ℕ) (x : Site) : tip r t x i = x i := by
  simp [tip,Pi.single_eq_of_ne hit]

private theorem mirror_shift (x : Site) (i : Fin 3) (k : ℤ) :
    (Normal.axis i).mirror k x = x + Pi.single i (k - 2*x i) := by
  rw [Normal.axis_mirror]
  funext j
  by_cases h : j = i
  · subst j
    simp [axisReflection]
    ring
  · simp [axisReflection,h]

private theorem norm_upper (hν : IsFreeBoundaryState betaChi ν) (hit : i ≠ t)
    (hk : (k - 2*x i).natAbs = r) :
    mirrorPair ν i k (dressed x {tip r t x}) ≤
      66 * amplitude ν (r/4)^2 * Threshold.axial ν r := by
  let y := (Normal.axis i).mirror k x
  have he : (Normal.axis i).mirror k (tip r t x) = tip r t y := by
    rw [mirror_shift,tip_coord hit]
    unfold y
    rw [mirror_shift]
    exact add_right_comm _ _ _
  have hm : y - x = Pi.single i (k - 2*x i) := by
    rw [show y = _ from mirror_shift _ _ _,add_sub_cancel_left]
  have hu : Far r x y := by
    rw [Far,dist_comm,dist_eq_norm,hm,Pi.norm_single,Int.norm_eq_abs,← Int.cast_abs,
      Int.abs_eq_natAbs,hk,Int.cast_natCast]
  have hg : twoPoint ν (x-y) = Threshold.axial ν r := by
    rw [← neg_sub,Threshold.twoPoint_neg hν,hm,← hk,← Threshold.axial_eq hν i,
      Int.natCast_natAbs]
    rcases le_total 0 (k - 2*x i) with hl | hl
    · rw [abs_of_nonneg hl]
    · rw [abs_of_nonpos hl,Pi.single_neg,Threshold.twoPoint_neg hν]
  rw [mirror_dressed,Finset.sum_singleton,Finset.sum_singleton,he]
  refine square hν hu ?_ ?_ ?_ hg
  · simpa only [Far,tip,dist_add_right] using hu.symm
  · rw [Far,dist_comm,tip_dist]
  · rw [Far,dist_comm,tip_dist]

private theorem along (hν : IsFreeBoundaryState betaChi ν) (hit : i ≠ t)
    (h : x i + r ≤ y i) :
    realPair ν (dressed x {tip r t x}) (dressed y {tip r t y}) ≤
      66 * amplitude ν (r/4)^2 * Threshold.axial ν r := by
  let k := 2*x i + (r:ℤ)
  let j := 2*y i - (r:ℤ)
  have hk : (↑(insert x {tip r t x} : Finset Site) : Set Site) ⊆ {z | 2 * z i ≤ k} := by
    intro z hz
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp only [Set.mem_ofPred_eq,k,tip_coord hit] <;> omega
  have hj : (↑(insert y {tip r t y} : Finset Site) : Set Site) ⊆ {z | j ≤ 2 * z i} := by
    intro z hz
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp only [Set.mem_ofPred_eq,j,tip_coord hit] <;> omega
  have hx := (insert x {tip r t x} : Finset Site).finite_toSet
  have hy := (insert y {tip r t y} : Finset Site).finite_toSet
  have hn := Threshold.axial_nonneg hν r
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq (66 * _ * _)]
  refine (reflection_sq_le hν i (show k ≤ j by unfold k j; omega) hx hk hy hj
    (continuous_dressed _ _) (dressed_local _ _)
    (continuous_dressed _ _) (dressed_local _ _)).trans ?_
  exact mul_le_mul (norm_upper hν hit (by unfold k; omega)) (norm_upper hν hit (by unfold j; omega))
    (mirrorPair_nonneg_right hν i hy hj (continuous_dressed _ _) (dressed_local _ _))
    (by positivity)

theorem transverse (hν : IsFreeBoundaryState betaChi ν) (h : Far r x y) :
    ∃ t : Fin 3, mixed ν x y (tip r t y) (tip r t x) ≤
      66 * amplitude ν (r/4)^2 * Threshold.axial ν r := by
  obtain ⟨i,hi⟩ := coordinate h
  obtain ⟨t,ht⟩ := exists_ne i
  refine ⟨t,?_⟩
  have he := pair_dressed ν x y {tip r t x} {tip r t y} id
  simp only [Finset.sum_singleton,id_eq,Function.comp_id] at he
  rw [← he]
  rw [Pi.sub_apply] at hi
  rcases le_total (x i) (y i) with hxy | hyx
  · exact along hν ht.symm (by omega)
  rw [realPair_comm]
  exact along hν ht.symm (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Mirror
end
