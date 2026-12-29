module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Screen
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two bounded sets on opposite sides of a dense record

Each set is screened by a panel on its own side of the layer. The two
panels are almost independent after the record, and so are the sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard

open MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi boxSum)
open UniqueCFT.Entropy (cmi cmi_symm)
open Window.Ramp (Panel truth sites reveal truth_union truth_read truth_disjoint read_disjoint
  sites_union sites_truth sites_read)
open Window.Ramp.White (table)
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The bound for two panels on opposite sides with the noise measured in
any unit comparable from below with the susceptibility. -/
def Across (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ L c ε : ℝ, 0 < L → 0 < c → 0 < ε → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ᶠ r : ℕ in atTop,
    ∀ X : ℝ, 0 < X → boxSum ν r ≤ L*X → ∀ (o : Site) (J : Finset Site), o 0 = 0 → Flat J →
      ((missing J o (N*r)).card : ℝ) ≤ η * r^2 →
        ∀ Y Y' : Panel, Y.Fits ((move o (box r)).filter fun x => c * r ≤ (x 0 : ℝ)) L →
          Y'.Fits ((move o (box r)).filter fun x => (x 0 : ℝ) ≤ -(c * r)) L →
            cmi (table hν X).H Y.read (truth J) Y'.read ≤ ε

theorem opposite_integer (hν : IsFreeBoundaryState betaChi ν) (hh : Across hν) (K : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∀ᶠ t : ℕ in atTop, ∀ J R X : Finset Site, Flat J →
      ((missing J 0 (N*t)).card : ℝ) ≤ η * t^2 →
      (∀ x ∈ R, ‖x‖ ≤ K*t ∧ 16*(t:ℝ) ≤ x 0) → (∀ x ∈ X, ‖x‖ ≤ K*t ∧ (x 0 : ℝ) ≤ -(16*t)) →
        Layer.cmi ν J R X ≤ ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨L,hL,hs⟩ := screen hν K he
  let M := K+12
  have hM : (0:ℝ) < M := by unfold M; positivity
  let L' := max L (Critical.slidingConstant * M^2)
  have hc : 0 < 4/(M:ℝ) := by positivity
  obtain ⟨η,N,hη,h⟩ := hh L' (4/M) (ε/3) (lt_max_of_lt_left hL) hc he
  refine ⟨η*M^2,N*M,by positivity,?_⟩
  have hm : Tendsto (fun t : ℕ => M*t) atTop atTop :=
    tendsto_id.const_mul_atTop' (by unfold M; omega)
  filter_upwards [hs,hm.eventually h,eventually_ge_atTop 1] with t ht hu h₁
  intro J R X hJ hj hR hX
  have h₁' : (1:ℝ) ≤ t := by exact_mod_cast h₁
  have hx₀ := NonGaussian.Threshold.boxSum_pos hν t
  obtain ⟨Y,w,hy,_,qy⟩ := ht R fun x hx => (hR x hx).1
  obtain ⟨Y',w',hy',_,qy'⟩ := ht X fun x hx => (hX x hx).1
  have up : ∀ x ∈ Y.support, ‖x‖ ≤ M*t ∧ 4*(t:ℝ) ≤ x 0 := fun x hx => by
    obtain ⟨y,h₂,h₃⟩ := hy x hx
    have h₄ := (abs_le.mp ((coordinate_le x y 0).trans h₃)).1
    have h₅ := norm_sub_norm_le x y
    unfold M
    push_cast
    exact ⟨by linarith only [h₅,h₃,(hR y h₂).1],by linarith only [h₄,(hR y h₂).2]⟩
  have down : ∀ x ∈ Y'.support, ‖x‖ ≤ M*t ∧ (x 0 : ℝ) ≤ -(4*t) := fun x hx => by
    obtain ⟨y,h₂,h₃⟩ := hy' x hx
    have h₄ := (abs_le.mp ((coordinate_le x y 0).trans h₃)).2
    have h₅ := norm_sub_norm_le x y
    unfold M
    push_cast
    exact ⟨by linarith only [h₅,h₃,(hX y h₂).1],by linarith only [h₄,(hX y h₂).2]⟩
  have hcM : 4/(M:ℝ)*((M*t : ℕ) : ℝ) = 4*t := by
    push_cast
    rw [← mul_assoc,div_mul_cancel₀ _ hM.ne']
  have hsc : boxSum ν (M*t) ≤ L' * boxSum ν t := by
    have hle : t ≤ M*t := Nat.le_mul_of_pos_left _ (by unfold M; omega)
    have h₂ := NonGaussian.Threshold.boxSum_scale hν h₁ hle
    rw [div_le_iff₀ (by positivity)] at h₂
    refine h₂.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_right L _) hx₀.le))
    push_cast
    field_simp
  have h₂ : cmi (table hν (boxSum ν t)).H Y.read (truth J) Y'.read ≤ ε/3 := by
    refine hu _ hx₀ hsc 0 J rfl hJ ?_ Y Y' ⟨fun x hx => ?_,fun x hx => ?_⟩ ⟨fun x hx => ?_,fun x hx => ?_⟩
    · rw [← Nat.mul_assoc]
      exact hj.trans_eq (by push_cast; ring)
    · refine Finset.mem_filter.mpr ⟨mem_cube.mpr ?_,hcM.trans_le (up x hx).2⟩
      rw [sub_zero]
      exact_mod_cast (up x hx).1
    · exact ⟨(w x hx).1,(w x hx).2.trans (le_max_left _ _)⟩
    · refine Finset.mem_filter.mpr ⟨mem_cube.mpr ?_,by rw [hcM]; exact (down x hx).2⟩
      rw [sub_zero]
      exact_mod_cast (down x hx).1
    exact ⟨(w' x hx).1,(w' x hx).2.trans (le_max_left _ _)⟩
  let S := table hν (boxSum ν t)
  have flat₀ : ∀ x ∈ J, (x 0 : ℝ) = 0 := fun x hx => by rw [hJ x hx,Int.cast_zero]
  have apart {A B : Finset Site} (h : ∀ x ∈ A, ∀ y ∈ B, (x 0 : ℝ) ≠ y 0) : Disjoint A B :=
    Finset.disjoint_left.mpr fun x hx hy => h x hx x hy rfl
  have hRJ : Disjoint R J := apart fun x hx y hy => by
    linarith [(hR x hx).2,flat₀ y hy]
  have hRX : Disjoint R X := apart fun x hx y hy => by linarith [(hR x hx).2,(hX y hy).2]
  have hXJ : Disjoint X J := apart fun x hx y hy => by linarith [(hX x hx).2,flat₀ y hy]
  have hXY : Disjoint X Y.support := apart fun x hx y hy => by linarith [(hX x hx).2,(up y hy).2]
  have hYY : Disjoint Y.support Y'.support := apart fun x hx y hy => by
    linarith [(up x hx).2,(down y hy).2]
  have gap (x y : Site) : (x 0 : ℝ) - y 0 ≤ ‖x - y‖ := (le_abs_self _).trans (coordinate_le x y 0)
  have h₃ : cmi S.H (truth R) (truth J ∪ Y.read) (truth X) ≤ ε/3 := by
    rw [Finset.union_comm]
    refine (S.ssa.cmi_le_chain ?_).trans ?_
    · intro i hi
      obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
      exact (Finset.disjoint_left.mp (truth_disjoint hRJ) hi hj).elim
    rw [← truth_union]
    refine qy _ fun x hx y hy => ?_
    rcases Finset.mem_union.mp hy with hy|hy
    · linarith only [gap x y,(hR x hx).2,flat₀ y hy,h₁']
    linarith only [gap x y,(hR x hx).2,(hX y hy).2,h₁']
  have h₄ : cmi S.H (truth X) (truth J ∪ Y'.read) Y.read ≤ ε/3 := by
    rw [Finset.union_comm]
    refine (S.ssa.cmi_le_chain ?_).trans ((coarse S (V := J ∪ Y.support) ?_ ?_ ?_).trans ?_)
    · intro i hi
      obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
      exact (Finset.disjoint_left.mp (truth_disjoint hXJ) hi hj).elim
    · intro i hi
      rwa [sites_union,sites_truth,sites_read] at hi
    · exact truth_disjoint (Finset.disjoint_union_right.mpr ⟨hXJ,hXY⟩)
    · exact Finset.disjoint_union_right.mpr ⟨truth_disjoint hXJ,truth_read X Y⟩
    refine qy' _ fun x hx y hy => ?_
    have h₅ := gap y x
    rw [norm_sub_rev] at h₅
    rcases Finset.mem_union.mp hy with hy|hy
    · linarith only [h₅,(hX x hx).2,flat₀ y hy,h₁']
    linarith only [h₅,(hX x hx).2,(up y hy).2,h₁']
  rw [← S.exact_cost,cmi_symm]
  refine (reveal S.ssa (truth_read X Y) (truth R) (truth J)).trans ?_
  have h₆ := reveal S.ssa (read_disjoint hYY) (truth X) (truth J)
  rw [cmi_symm S.H Y.read (truth J) (truth X),cmi_symm S.H Y.read (truth J ∪ Y'.read)] at h₆
  rw [cmi_symm S.H (truth X) (truth J ∪ Y.read)]
  exact (add_le_add (h₆.trans (add_le_add h₂ h₄)) h₃).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard
end
