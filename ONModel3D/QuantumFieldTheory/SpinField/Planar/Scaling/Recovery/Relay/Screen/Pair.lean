module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Shell
import Mathlib.Tactic.Push

/-! The two nested screens can be selected in the same precision unit.
The inner one screens the true spins supporting the outer report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

open Filter Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)
open Recovery.Block
open Recovery.Block.Screen (region)
open Ramp (Panel truth truth_disjoint)

private theorem physical_box {e : Site × Site} {n M K : ℕ}
    (h : Size e n M) (hK : K ≤ n) :
    rect (inflate e (2*K)) ⊆ move e.1 (box ((M+2)*n)) := by
  intro x hx
  apply Cover.mem_cube.mpr
  intro i
  have hw := (h i).2
  have hm : 0 ≤ (M:ℤ)*n := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hi := mem_rect.mp hx i
  simp only [inflate] at hi
  rw [Nat.add_mul]
  push_cast
  omega

theorem pair {ν : Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν)
    (M L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ {n k K : ℕ} {e : Site × Site},
      Size e n M → 100*r ≤ k → 4*k ≤ K → K ≤ n → n ≤ L*r →
      ∀ (plane : Site × Site) (A B : Finset Site),
      A ⊆ rect (inflate e (k/2)) → Disjoint (rect (inflate e (2*K))) B →
      let Z := rect plane \ (A ∪ B)
      let E := (Ramp.White.table hν (boxSum ν r)).H
      ∃ Y W : Panel,
        Y.Fits (move e.1 (box ((M+2)*n))) H ∧ W.Fits (move e.1 (box ((M+2)*n))) H ∧
        Disjoint Y.support W.support ∧
        cmi E (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε ∧
        cmi E (truth Y.support) (truth Z ∪ W.read) (truth A) ≤ ε := by
  obtain ⟨H,hH,h⟩ := free hν (Cover.count M L) ε hε
  refine ⟨H,hH,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with r hg hr
  intro n k K e he hk hkK hK hn plane A B ha hb Z E
  obtain ⟨T,U,hT,hU,hsep,hsep',hTsub,hUsub,hTrect,hUrect⟩ :=
    nested plane he hr hk hkK hK hn ha hb
  obtain ⟨Y,hY,hc⟩ := hg T hT Z hTrect
  obtain ⟨W,hW,hc'⟩ := hg U hU Z hUrect
  have hbox := physical_box he hK
  have hd : Disjoint (region T (2*r)) A := by
    rcases hsep'.2.2 with ⟨hp,hq⟩|⟨hp,hq⟩
    · exact (hq.mono_left hp).symm
    exact hq.mono_left hp
  have hsmall : cmi E (truth Y.support) (truth Z ∪ W.read) (truth A) ≤ ε := by
    apply le_trans _ (hc' A (region T (2*r)) (rect (inflate e k)) hsep')
    exact (Ramp.White.table hν (boxSum ν r)).ssa.cmi_mono
      (image_subset_image hY.1) (Subset.refl _) (truth_disjoint hd)
  exact ⟨Y,W,⟨hY.1.trans (hTsub.trans hbox),hY.2⟩,⟨hW.1.trans (hUsub.trans hbox),hW.2⟩,
    (hsep'.2.1.mono hW.1 hY.1).symm,hc A B (rect (inflate e K)) hsep,hsmall⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
end
