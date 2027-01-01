module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Axis.Line

/-! Only singleton indices contribute to the linear term after substitution along an actual ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Reference Reference.Action Reference.Action.Series
open Actual.Axis MvPowerSeries Finset
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [Module ℝ E] in
private theorem first_sum (f : (ι →₀ ℕ) → E) (h : f 0 = 0) :
    ∑ d ∈ terms ι 1, f d = ∑ i, f (Finsupp.single i 1) := by
  have hz : (0 : ι →₀ ℕ) ∈ terms ι 1 := mem_terms.mpr (by simp)
  rw [← add_sum_erase _ _ hz,h,zero_add]
  symm
  refine sum_bij (fun i _ => Finsupp.single i 1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    simp [mem_terms]
  · exact fun _ _ _ _ he => Finsupp.single_left_injective one_ne_zero he
  intro d hd
  obtain ⟨h₀,hd⟩ := mem_erase.mp hd
  obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp h₀
  rw [Finsupp.zero_apply] at hi
  obtain ⟨a,ha⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  have hm := mem_terms.mp hd
  rw [ha,map_add,Finsupp.degree_single] at hm
  rw [(Finsupp.degree_eq_zero_iff a).mp (by omega),add_zero] at ha
  exact ⟨i,mem_univ _,ha.symm⟩

theorem first_pull (a : ι → MvPowerSeries Unit ℝ) (x : Series ι E) :
    term (Finsupp.single () 1) (pull a x) =
      ∑ i, coeff (Finsupp.single () 1) (a i) • term (Finsupp.single i 1) x := by
  rw [term_pull,Finsupp.degree_single,first_sum]
  · exact sum_congr rfl fun _ _ => by rw [Finsupp.prod_single_index,pow_one]; simp
  simp

theorem first_subst {a : ι → MvPowerSeries Unit ℝ} (ha : ∀ i, constantCoeff (a i) = 0)
    (x : MvPowerSeries ι ℝ) :
    coeff (Finsupp.single () 1) (subst a x) =
      ∑ i, coeff (Finsupp.single () 1) (a i) * coeff (Finsupp.single i 1) x := by
  rw [reduced_coeff ha,Finsupp.degree_single,first_sum]
  · exact sum_congr rfl fun _ _ => by rw [Finsupp.prod_single_index,pow_one]; simp
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
