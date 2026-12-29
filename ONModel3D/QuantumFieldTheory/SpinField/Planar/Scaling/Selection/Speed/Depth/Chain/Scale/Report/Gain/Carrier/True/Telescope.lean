module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Pure
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Alternating sums over the lower corner of a box. If a function of
the lower corner vanishes for empty boxes, the alternating sums over
all cells of a cube return its value at the lowest corner. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

/-- The corner of the unit cube with coordinates 0 or 1. -/
@[expose] def step (h : Fin 3 → Bool) : Site := fun j => if h j then 1 else 0

@[expose] def sign (h : Fin 3 → Bool) : ℝ := ∏ j, if h j then (-1:ℝ) else 1

theorem abs_sign (h : Fin 3 → Bool) : |sign h| = 1 := by
  rw [sign,abs_prod]
  refine prod_eq_one fun j _ => ?_
  split <;> norm_num

/-- The alternating sum over the eight lower corners v and v+1. -/
@[expose] def corners (g : Site → ℝ) (v : Site) : ℝ := ∑ h : Fin 3 → Bool, sign h * g (v + step h)

theorem corners_sum (N : ℕ) (g : Site → ℝ) (hg : ∀ u : Site, (∃ j, (N:ℤ) < u j) → g u = 0) :
    ∑ v ∈ box N, corners g v = g fun _ => -(N:ℤ) := by
  let U : Finset Site := Fintype.piFinset fun _ => Finset.Icc (-(N:ℤ)) (N+1)
  let w (b : Bool) (t : ℤ) : ℝ := if b then (if t-1 ∈ Finset.Icc (-(N:ℤ)) N then -1 else 0)
    else if t ∈ Finset.Icc (-(N:ℤ)) N then 1 else 0
  have hmem (v : Site) : v ∈ box N ↔ ∀ j, v j ∈ Finset.Icc (-(N:ℤ)) N := by
    rw [box_mem_iff]
    simp only [Finset.mem_Icc]
  have h₁ (h : Fin 3 → Bool) : ∑ v ∈ box N, sign h * g (v + step h) =
      ∑ u ∈ U, (∏ j, w (h j) (u j)) * g u := by
    have hw (u : Site) : (∏ j, w (h j) (u j)) = if u - step h ∈ box N then sign h else 0 := by
      by_cases hu : u - step h ∈ box N
      · rw [ite_eq_left hu,sign]
        refine prod_congr rfl fun j _ => ?_
        have hj := (hmem _).mp hu j
        cases hb : h j <;> simp_all [w,step]
      · rw [ite_eq_right hu]
        obtain ⟨j,hj⟩ := not_forall.mp (mt (hmem _).mpr hu)
        refine prod_eq_zero (mem_univ j) ?_
        cases hb : h j <;> simp_all [w,step]
    simp only [hw,ite_mul,zero_mul]
    rw [← sum_filter]
    refine sum_nbij' (fun v => v + step h) (fun u => u - step h) ?_ ?_ ?_ ?_ ?_
    · intro v hv
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,by rwa [add_sub_cancel_right]⟩
      have hj := Finset.mem_Icc.mp ((hmem v).mp hv j)
      rw [Finset.mem_Icc,Pi.add_apply,step]
      split <;> omega
    · exact fun u hu => (mem_filter.mp hu).2
    · exact fun v _ => add_sub_cancel_right v _
    · exact fun u _ => sub_add_cancel u _
    · exact fun _ _ => rfl
  have h₂ (u : Site) : (∑ h : Fin 3 → Bool, ∏ j, w (h j) (u j)) = ∏ j, (w true (u j) + w false (u j)) := by
    have h := Finset.prod_univ_sum (fun _ : Fin 3 => (Finset.univ : Finset Bool)) fun j b => w b (u j)
    simp only [Fintype.sum_bool,Fintype.piFinset_univ] at h
    exact h.symm
  unfold corners
  rw [sum_comm]
  simp only [h₁]
  rw [sum_comm]
  simp only [← sum_mul,h₂]
  refine (sum_eq_single (fun _ => -(N:ℤ)) (fun u hu hne => ?_) fun hn => ?_).trans ?_
  · by_cases hb : ∃ j, (N:ℤ) < u j
    · rw [hg u hb,mul_zero]
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
      have h₃ : u j ≤ N := not_lt.mp (not_exists.mp hb j)
      have h₄ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu j)
      rw [prod_eq_zero (mem_univ j) (by
        have ha : u j - 1 ∈ Finset.Icc (-(N:ℤ)) N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
        have hb : u j ∈ Finset.Icc (-(N:ℤ)) N := Finset.mem_Icc.mpr ⟨h₄.1,h₃⟩
        simp only [w,ite_true,Bool.false_eq_true,ite_false,ite_eq_left ha,ite_eq_left hb]
        norm_num),zero_mul]
  · exact (hn (Fintype.mem_piFinset.mpr fun _ => Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)).elim
  · have ha : -(N:ℤ) - 1 ∉ Finset.Icc (-(N:ℤ)) N := by
      rw [Finset.mem_Icc]
      omega
    have hb : -(N:ℤ) ∈ Finset.Icc (-(N:ℤ)) N := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    simp only [w,ite_true,Bool.false_eq_true,ite_false,ite_eq_right ha,ite_eq_left hb,zero_add,
      prod_const_one,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
