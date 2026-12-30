module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Sparse.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Row
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two bounded sets on opposite sides of a dense layer record.
The two screens are fixed before taking volume limits. Their finite
sample comparison passes to the infinite thermal row by convergence
of the true spin information. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Equator.Arm.Opening.Guard (Flat missing)

open NonGaussian (boxSum)
open Equator.Window
open Equator.Window.Ramp (Panel truth sites reveal truth_union truth_read truth_disjoint read_disjoint
  sites_union sites_truth sites_read)
open UniqueCFT.Entropy (cmi cmi_symm)
open Equator.Arm.Opening.Guard (mem_cube coordinate_le)
open scoped Classical

set_option maxHeartbeats 900000 in
theorem opposite_integer (hU : Sheet.Screen.Uniform) (hh : Across) (K : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∃ δ > (0:ℝ),
    ∀ᶠ t : ℕ in atTop, ∀ β : Band, (t:ℝ)*Thermal.m β ≤ δ → ∀ J R X : Finset Site, Flat J →
      ((missing J 0 (N*t)).card : ℝ) ≤ η * t^2 →
      (∀ x ∈ R, ‖x‖ ≤ K*t ∧ 16*(t:ℝ) ≤ x 0) → (∀ x ∈ X, ‖x‖ ≤ K*t ∧ (x 0 : ℝ) ≤ -(16*t)) →
        information β J R X ≤ ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨L,θ,hL,hθ,hs⟩ := screen hU K he
  let M := K+12
  have hM : (0:ℝ) < M := by unfold M; positivity
  let L' := max L (Critical.slidingConstant * M^2)
  have hc : 0 < 4/(M:ℝ) := by positivity
  obtain ⟨η,N,hη,δ,hδ,h⟩ := hh L' (4/M) (ε/3) (lt_max_of_lt_left hL) hc he
  refine ⟨η*M^2,N*M,by positivity,min θ (δ/M),by positivity,?_⟩
  have hm : Tendsto (fun t : ℕ => M*t) atTop atTop :=
    tendsto_id.const_mul_atTop' (by unfold M; omega)
  filter_upwards [hs,hm.eventually h,eventually_ge_atTop 1] with t ht hu h₁
  intro β hb J R X hJ hj hR hX
  let ν := XY.freeState β
  have hν := Detect.Row.of_band β
  specialize ht β (le_min_iff.mp hb).1
  have hm' : ((M*t : ℕ):ℝ)*Thermal.m β ≤ δ := by
    rw [Nat.cast_mul,mul_assoc,mul_comm]
    exact (le_div_iff₀ hM).mp (le_min_iff.mp hb).2
  specialize hu β hm'
  have h₁' : (1:ℝ) ≤ t := by exact_mod_cast h₁
  have hx₀ := hν.boxSum_pos t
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
    have h₂ := hν.boxSum_scale h₁ hle
    rw [div_le_iff₀ (by positivity)] at h₂
    refine h₂.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_right (le_max_right L _) hx₀.le))
    push_cast
    unfold ν
    field_simp
  have hpair : ∀ᶠ n : ℕ in atTop,
      cmi (Ramp.White.H (sample β n) (boxSum ν t)) Y.read (truth J) Y'.read ≤ ε/3 := by
    have hmiss : ((missing J 0 (N*(M*t))).card : ℝ) ≤ η * ((M*t:ℕ):ℝ)^2 := by
      rw [← Nat.mul_assoc]
      exact hj.trans_eq (by push_cast; ring)
    filter_upwards [hu _ hx₀ hsc 0 J rfl hJ hmiss] with n hn
    refine hn Y Y' ⟨fun x hx => ?_,fun x hx => ?_⟩ ⟨fun x hx => ?_,fun x hx => ?_⟩
    · refine Finset.mem_filter.mpr ⟨mem_cube.mpr ?_,hcM.trans_le (up x hx).2⟩
      rw [sub_zero]
      exact_mod_cast (up x hx).1
    · exact ⟨(w x hx).1,(w x hx).2.trans (le_max_left _ _)⟩
    · refine Finset.mem_filter.mpr ⟨mem_cube.mpr ?_,by rw [hcM]; exact (down x hx).2⟩
      rw [sub_zero]
      exact_mod_cast (down x hx).1
    exact ⟨(w' x hx).1,(w' x hx).2.trans (le_max_left _ _)⟩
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
  have q₁ := qy (J ∪ X) (by
    intro x hx y hy
    rcases Finset.mem_union.mp hy with hy|hy
    · linarith only [gap x y,(hR x hx).2,flat₀ y hy,h₁']
    linarith only [gap x y,(hR x hx).2,(hX y hy).2,h₁'])
  have q₂ := qy' (J ∪ Y.support) (by
    intro x hx y hy
    have h₅ := gap y x
    rw [norm_sub_rev] at h₅
    rcases Finset.mem_union.mp hy with hy|hy
    · linarith only [h₅,(hX x hx).2,flat₀ y hy,h₁']
    linarith only [h₅,(hX x hx).2,(up y hy).2,h₁'])
  let U := R ∪ X ∪ J ∪ Y.support ∪ Y'.support
  have hr : R ⊆ U := Finset.subset_union_left.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hx : X ⊆ U := Finset.subset_union_right.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have hJ' : J ⊆ U := Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have hy₀ : Y.support ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hy₁ : Y'.support ⊆ U := Finset.subset_union_right
  refine le_of_tendsto (cmi_limit β J R X) ?_
  filter_upwards [eventually_subset_box (neighborhood U),hpair,q₁,q₂] with n hn hp hq hr'
  have hv : LayerBridge.Surface.InRegion β U (sample β n) :=
    Detect.Window.Ramp.Budget.Density.in_region XY.aligned hn
  have hw := (hv U (Finset.Subset.refl _)).window
  let T := Ramp.Shell.H (sample β n) (boxSum ν t) U
  have ht := Detect.Window.Ramp.Shell.submodular hw (boxSum ν t)
  have h₂ : cmi T Y.read (truth J) Y'.read ≤ ε/3 := by
    refine (Ramp.Shell.cmi_eq _ _ ?_ ?_ ?_).trans_le hp
    · rwa [sites_read]
    · rwa [sites_truth]
    · rwa [sites_read]
  have h₃ : cmi T (truth R) (truth J ∪ Y.read) (truth X) ≤ ε/3 := by
    rw [Finset.union_comm]
    refine (ht.cmi_le_chain ?_).trans ?_
    · intro i hi
      obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
      exact (Finset.disjoint_left.mp (truth_disjoint hRJ) hi hj).elim
    rw [← truth_union]
    refine (Ramp.Shell.cmi_eq _ _ ?_ ?_ ?_).trans_le hq
    · rwa [sites_truth]
    · rwa [sites_read]
    · rw [sites_truth]
      exact Finset.union_subset hJ' hx
  have h₄ : cmi T (truth X) (truth J ∪ Y'.read) Y.read ≤ ε/3 := by
    rw [Finset.union_comm]
    refine (ht.cmi_le_chain ?_).trans ((coarse hw (V := J ∪ Y.support) ?_ ?_ ?_).trans ?_)
    · intro i hi
      obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hi
      exact (Finset.disjoint_left.mp (truth_disjoint hXJ) hi hj).elim
    · intro i hi
      rwa [sites_union,sites_truth,sites_read] at hi
    · exact truth_disjoint (Finset.disjoint_union_right.mpr ⟨hXJ,hXY⟩)
    · exact Finset.disjoint_union_right.mpr ⟨truth_disjoint hXJ,truth_read X Y⟩
    refine (Ramp.Shell.cmi_eq _ _ ?_ ?_ ?_).trans_le hr'
    · rwa [sites_truth]
    · rwa [sites_read]
    · rw [sites_truth]
      exact Finset.union_subset hJ' hy₀
  rw [← Panel.exact_cost (boxSum ν t) hn hJ' hr hx,cmi_symm]
  refine (reveal ht (truth_read X Y) (truth R) (truth J)).trans ?_
  have h₆ := reveal ht (read_disjoint hYY) (truth X) (truth J)
  rw [cmi_symm T Y.read (truth J) (truth X),cmi_symm T Y.read (truth J ∪ Y'.read)] at h₆
  rw [cmi_symm T (truth X) (truth J ∪ Y.read)]
  exact (add_le_add (h₆.trans (add_le_add h₂ h₄)) h₃).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
