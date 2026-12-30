module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Block.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Table.Join
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Screening and the transverse estimate give a bound for the true
spins in two blocks. The pins can include previously read portions
of both blocks. The common spin is included among the pins. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open Equator.Window.Ramp
open Equator.Window.Bridge (in_cube exponent calibration_of_twist)
open Equator.Prior.Sheet (Thin cube_mono)
open Stress.Fixed (exterior)
open UniqueCFT.Entropy (cmi cmi_symm)

variable {μ : Channel.State} {B : ℝ}

private theorem drop_left (H : Finset Label → ℝ) (P S Q : Finset Site) :
    cmi H (truth P) (truth S) (truth Q) = cmi H (truth (P \ S)) (truth S) (truth Q) := by
  have h : truth (P \ S) ∪ truth S = truth P ∪ truth S := by
    rw [← truth_union,← truth_union,sdiff_union_self_eq_union]
  rw [cmi,cmi,h]

theorem pair_cost (hμ : IsFreeBoundaryState betaChi μ) (hB : 0 ≤ B) :
    ∃ (e : ℕ) (C : ℝ), 1 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∀ {Λ : Finset Site} {o : ↥Λ} {f : ↥Λ → ℝ} {m : ℝ} {c d : Site} {P S Q : Finset Site},
      Isolated o f → ∀ hf : 0 ≤ f, 0 ≤ m → energy μ m (80*R) ≤ 1 →
      Wing o f m R c → Wing o f m R d → 12*(R:ℝ)+1 < dist c d →
      P ⊆ move c (box R) → Q ⊆ move d (box R) → o.val ∈ S → S ⊆ Λ →
      (∀ J ⊆ S, Thin J B) → Suppressed f R c d (1 / t^e) →
      cmi (White.H (graphLaw (ghost betaChi_pos.le o hf) (exterior 0)) (boxSum μ (2*R)))
        (truth P) (truth S) (truth Q) ≤ 2 * energy μ m (80*R) + C/t := by
  obtain ⟨D,K,ν,a⟩ := calibration_of_twist hμ Current.bounded_twist
  obtain ⟨l,A,hA,h⟩ := screen hμ hB
  refine ⟨exponent l 1,2*A + 1,by linarith only [hA],?_⟩
  filter_upwards [h,cross a l hB] with t ht hc
  filter_upwards [ht,eventually_ge_atTop 1] with R hr hR
  intro Λ o f m c d P S Q hi hf hm he h₁ h₂ hcd hp hq ho hS hh hs
  have h₃ : move c (box (4*R)) ⊆ Λ := (cube_mono (by omega)).trans h₁.room
  have h₄ : move d (box (4*R)) ⊆ Λ := (cube_mono (by omega)).trans h₂.room
  have hd : Disjoint (move c (box (4*R))) (move d (box (4*R))) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rw [in_cube,dist_comm] at hx
    rw [in_cube] at hy
    push_cast at hx hy
    linarith only [hx,hy,dist_triangle c x d,hcd,Nat.cast_nonneg (α := ℝ) R]
  obtain ⟨L,hL,hL'⟩ := hr hi hf hm he h₁.away h₁.weak h₁.room (sdiff_subset.trans hp)
    inter_subset_right (hh _ inter_subset_left) (sdiff_disjoint.mono_right inter_subset_left)
  obtain ⟨Y,hY,hY'⟩ := hr hi hf hm he h₂.away h₂.weak h₂.room (sdiff_subset.trans hq)
    inter_subset_right (hh _ inter_subset_left) (sdiff_disjoint.mono_right inter_subset_left)
  have hxy := hc hi hf hR he h₁ h₂ hcd ho hS (hh _ (Subset.refl _)) hL hY hs
  have hj := Table.join (ghost betaChi_pos.le o hf) (exterior 0) (boxSum μ (2*R))
    h₃ h₄ hd hS ((sdiff_subset.trans hp).trans (cube_mono (by omega)) : P \ S ⊆ _)
    ((sdiff_subset.trans hq).trans (cube_mono (by omega)) : Q \ S ⊆ _) hL.1 hY.1
  rw [drop_left _ P,cmi_symm,drop_left _ Q,cmi_symm]
  exact hj.trans ((add_le_add (add_le_add hL' hY') hxy).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block
end
