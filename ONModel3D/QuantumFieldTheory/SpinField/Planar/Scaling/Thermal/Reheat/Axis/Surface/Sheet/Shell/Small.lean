module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Tail
import Mathlib.Tactic.Linarith

/-! For small cubes the number of bonds crossing the boundary
already gives a temperature-independent bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell

open Filter MeasureTheory Finset StatisticalMechanics
open Equator.Prior.Sheet (cube_mono)
open Equator.Window.Bridge (in_cube)
open Equator.Window.Ramp (neighbor_ball)
open Equator
open Equator.Prior (cmi)
open Equator.Prior.Sheet (blank blank_read)
open Detect (Coupling coupling_pos coupling_le)
open NonGaussian (betaChi)
open Stress.Fixed.Construction.Displacement.Report

variable {R r n t k l : ℕ} {o c d : Site} {A B J P T U V : Finset Site}

/-- Information of a finite set of spins in terms of its volume. -/
private theorem crossing {β : ℝ} [Coupling β] {U W : Finset Site} (hu : neighborhood U ⊆ box n) (hj : J ⊆ U) (hp : P ⊆ U)
    (ht : T ⊆ U) (hW : neighborhood P ⊆ W) (hd : Disjoint P (J ∪ T)) :
    cmi (sample β n) J P T ≤ 12 * |betaChi| * W.card := by
  have hν : LayerBridge.Surface.InRegion β U (sample β n) :=
    Detect.Window.Ramp.Budget.Density.in_region _ hu
  have ha : J ∪ T ⊆ U := union_subset hj ht
  have hs : ∀ x ∈ P, ∀ y ∈ J ∪ T, 3*(1/3:ℝ) ≤ dist x y := by
    intro x hx y hy
    have hne : x ≠ y := fun h => disjoint_left.mp hd hx (h ▸ hy)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have h₁ : (1:ℝ) ≤ dist (x i) (y i) := by
      rw [Int.dist_eq]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    linarith [h₁.trans (dist_le_pi_dist x y i)]
  have hf : Window.Ramp.Budget.Buffer.far P blank.support (1/3) = ∅ :=
    filter_empty _
  have hg : Window.Ramp.Budget.Buffer.near P blank.support (1/3) = ∅ :=
    filter_empty _
  obtain ⟨s⟩ := Detect.Window.Ramp.Budget.Density.energy (V := J ∪ T) (W := P) (J := W)
    (fun D h => hν D (h.trans (union_subset ha hp))) hd.symm (hW.trans subset_union_right)
  have hm := Detect.Window.Ramp.Budget.Buffer.charge (J := J) (P := T) (W := P) hν 1 blank
    (by norm_num : (0:ℝ) < 1/3) hs ha hp (empty_subset _)
    (C := 12 * |β| * W.card) (by
      rw [Window.Ramp.Budget.Buffer.outside,Window.Ramp.Budget.Buffer.inside,hf,hg,
        union_empty,union_empty]
      exact s)
  have he : (Window.Ramp.Budget.Buffer.part blank
      (Window.Ramp.Budget.Buffer.center P blank.support (1/3))).read = ∅ := by
    have h : Window.Ramp.Budget.Buffer.center P blank.support (1/3) = ∅ :=
      subset_empty.mp sdiff_subset
    unfold Window.Ramp.Budget.Buffer.part
    rw [h]
    simp [Window.Ramp.Panel.read]
  rw [blank_read,union_empty,Window.Ramp.Budget.Buffer.price,he] at hm
  rw [local_cmi β hu 1 hj hp ht,UniqueCFT.Entropy.cmi_symm]
  have hβ : |β| ≤ |betaChi| := (abs_of_pos (coupling_pos β)).trans_le
    ((coupling_le β).trans (le_abs_self _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hβ (by norm_num)) (Nat.cast_nonneg _))
  simpa [UniqueCFT.Entropy.cmi] using hm

/-- Cubes of bounded radius need no condition on the record. -/
theorem small (s₀ : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) [Coupling β], ∀ {n s : ℕ} {o : Site} {J P T : Finset Site},
    1 ≤ s → s ≤ s₀ → move o (box (8*s)) ⊆ box n → J ⊆ box n → P ⊆ move o (box s) →
      T ⊆ box n → Disjoint T (move o (box (2*s))) → Disjoint P J → cmi (sample β n) J P T ≤ C := by
  refine ⟨12 * |betaChi| * (move 0 (box (s₀+1))).card,by positivity,?_⟩
  intro β _ n s o J P T hs hs' hn hj hP hT hd hJ
  let N := move o (box (s+1))
  let V := move o (box s)
  have hN : neighborhood N ⊆ box n :=
    (neighbor_ball o (s+1)).trans ((cube_mono (by omega)).trans hn)
  have hV : V ⊆ N := cube_mono (by omega)
  refine (reduce β (V := V) (N := N) (neighbor_ball o s) ((subset_neighborhood N).trans hN) hj hP hT
    (hd.mono_right (cube_mono (by omega)))).trans ?_
  refine (crossing (β := β) (W := N) hN inter_subset_right (hP.trans hV) sdiff_subset
    ((Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors hP).trans
      (neighbor_ball o s)) ?_).trans ?_
  · exact disjoint_union_right.mpr ⟨hJ.mono_right inter_subset_left,
      disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 (hP hx)⟩
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by positivity)
  unfold N move
  rw [card_map,card_map]
  exact card_le_card ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Shell
end
