module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Known
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Reduce
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Crossing bonds bound the positive information density on every
event by the volume of the inner set. No scale has to be large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open LayerBridge.Surface (InRegion)
open Window
open Window.Ramp.Budget.Centered (increment)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : ℝ} {U J P T W : Finset Site}

theorem increment_symm (Y : Window.Ramp.Panel) (p : Window.Ramp.White.Sample) :
    increment ν X U J P T Y p = increment ν X U J T P Y p := by
  unfold increment
  dsimp only
  rw [union_right_comm J P T]
  ring

theorem chance_crossing (hν : InRegion betaChi U ν) (hJ : J ⊆ U) (hP : P ⊆ U) (hT : T ⊆ U)
    (hW : neighborhood P ⊆ W) (hd : Disjoint P (J ∪ T)) (e : Set Window.Ramp.White.Sample) :
    (∫ p in e, max (increment ν X U J P T blank p) 0 ∂Window.Ramp.White.law ν X) ≤
      (12 * |betaChi| * W.card + 12) * √((Window.Ramp.White.law ν X).real e) := by
  have ha : J ∪ T ⊆ U := union_subset hJ hT
  have hs : ∀ x ∈ P, ∀ y ∈ J ∪ T, 3*(1/3:ℝ) ≤ dist x y := by
    intro x hx y hy
    have hne : x ≠ y := fun h => disjoint_left.mp hd hx (h ▸ hy)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have h₁ : (1:ℝ) ≤ dist (x i) (y i) := by
      rw [Int.dist_eq]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
    linarith [h₁.trans (dist_le_pi_dist x y i)]
  have hf : Window.Ramp.Budget.Buffer.far P blank.support (1/3) = ∅ := filter_empty _
  have hg : Window.Ramp.Budget.Buffer.near P blank.support (1/3) = ∅ := filter_empty _
  obtain ⟨s⟩ := Window.Ramp.Budget.Density.energy (V := J ∪ T) (W := P) (J := W)
    (fun D h => hν D (h.trans (union_subset ha hP))) hd.symm (hW.trans subset_union_right)
  have hside (l : ℝ) : Window.Ramp.Budget.Buffer.part blank
      (Window.Ramp.Budget.Buffer.side P blank.support l) = blank := by
    have h : Window.Ramp.Budget.Buffer.side P blank.support l = ∅ :=
      subset_empty.mp Window.Ramp.Budget.Buffer.side_subset
    unfold Window.Ramp.Budget.Buffer.part
    rw [h]
    rfl
  have hm := Window.Ramp.Budget.Centered.event (J := J) (P := T) (W := P) (F := 0) hν X blank
    (by norm_num : (0:ℝ) < 1/3) hs ha hP (empty_subset _)
    (b := 12 * |betaChi| * W.card) (by
      rw [Window.Ramp.Budget.Buffer.outside,Window.Ramp.Budget.Buffer.inside,hf,hg,
        union_empty,union_empty]
      exact s) (by positivity) (fun E => by
        simp [Window.Ramp.Budget.Centered.middle,hside]) e
  rw [add_zero] at hm
  simpa only [increment_symm (P := P)] using hm

theorem chance_small {c : Site} {R : ℕ} {Λ : Finset Site} (σ : SpinConfiguration 2) (hR : 0 < R)
    (hΛ : move c (box (20*R)) ⊆ Λ) (hJ : J ⊆ window c R) (hP : P ⊆ move c (box R))
    (hT : T ⊆ window c R) (hd : Disjoint P (J ∪ T)) (e : Set Window.Ramp.White.Sample) :
    (∫ p in e, max (increment (volumeLaw betaChi Λ 0 σ) X (window c R) J P T blank p) 0
      ∂Window.Ramp.White.law (volumeLaw betaChi Λ 0 σ) X) ≤
      ((1500 * |betaChi| + 12) * (R:ℝ)^3) *
        √((Window.Ramp.White.law (volumeLaw betaChi Λ 0 σ) X).real e) := by
  have h := chance_crossing (X := X) (window_region hR hΛ σ) hJ (hP.trans (cube_mono (by omega))) hT
    (W := move c (box (2*R))) ((Stress.Fixed.Construction.Displacement.Report.Layer.Ramp.neighbors
      hP).trans ((Window.Ramp.neighbor_ball c R).trans (cube_mono (by omega)))) hd e
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hc := Window.Bridge.site_count (r := R) hR (Subset.refl (move c (box (2*R))))
  have hb := abs_nonneg betaChi
  have h1 : (1:ℝ) ≤ (R:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hR)
  calc
    _ ≤ 12 * |betaChi| * (125 * (R:ℝ)^3) + 12 * (R:ℝ)^3 :=
      add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) (by linarith)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
