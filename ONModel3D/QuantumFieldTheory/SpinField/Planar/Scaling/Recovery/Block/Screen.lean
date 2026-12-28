module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Screen.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Panel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single bounded-precision panel screens any finite separator
covered by the true cubes. The result is uniform over the remote
record and over all possible orderings of the cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open Critical NonGaussian Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Ramp (Panel Label Table truth sites truth_union sites_union sites_truth sites_read
  truth_disjoint truth_read)


variable {ν : Ramp.Channel.State} {L X ε : ℝ} {m r : ℕ} {Y : Panel}
    {A B D T : Finset Site}

def Separates (T : Finset Site) (r : ℕ) (A B D : Finset Site) : Prop :=
  (neighborhood D \ D ⊆ region T r) ∧ Disjoint (region T (2*r)) B ∧
    ((A ⊆ D ∧ Disjoint D B) ∨ (B ⊆ D ∧ Disjoint D A))

def Uniform (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
    ∀ᶠ r : ℕ in atTop, ∀ T : Finset Site, T.card ≤ m → Cover.bounded T r →
      ∃ Y : Panel, Y.Fits (region T (2*r)) L ∧ ∀ A B D : Finset Site,
        Separates T r A B D →
        cmi (Ramp.White.table hν (boxSum ν r)).H (truth B) Y.read (truth A) ≤ ε

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hc : Transfer ν)
    (hs : Offer ν) : Uniform hν := by
  obtain ⟨M,hM,h⟩ := hc
  intro m ε hε
  let e := ε / ((m:ℝ)+1) / M
  have he : 0 < e := by positivity
  obtain ⟨L,hL,hf⟩ := hs m e he
  refine ⟨L,hL,?_⟩

  filter_upwards [h,hf] with r hr hg
  intro T ht hb
  obtain ⟨Y,hY,hc⟩ := hg T ht hb
  refine ⟨Y,hY,?_⟩
  intro A B D hd
  refine close hν hd.1 hd.2.1 hd.2.2 ?_
  have hp (c) (hc' : c ∈ T) (U) (hu : U ⊆ T) :
      cost ν (boxSum ν r) c r (region U r ∩ move c (box (2*r)))
        (clip Y (move c (box (2*r)))) ≤ M * e := by
    have hw := hr c (region U r ∩ move c (box (2*r))) inter_subset_right
      (clip Y (move c (box (2*r)))) inter_subset_right
      (fun _ hi => (hY.2 _ (mem_inter.mp hi).1).1)
    exact hw.trans (mul_le_mul_of_nonneg_left (hc c hc' U hu) hM.le)
  refine (chain hν hd.2.1 hp).trans ?_
  refine (mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ (m:ℝ)+1 from
    (Nat.cast_le.mpr ht).trans (le_add_of_nonneg_right zero_le_one)) (mul_pos hM he).le).trans_eq ?_
  rw [show M * e = ε / ((m:ℝ)+1) from mul_div_cancel₀ _ hM.ne', mul_div_cancel₀ _ (by positivity)]

theorem account (hν : IsFreeBoundaryState betaChi ν) (h : Separates T r A B D)
    (hy : Y.Fits (region T (2*r)) L)
    (hc : cmi (Ramp.White.table hν X).H (truth B) Y.read (truth A) ≤ ε) :
    Stress.Fixed.Construction.Displacement.Report.Layer.cmi ν ∅ B A ≤
      (Recovery.Layer.panelCost ν X Y B).toReal + ε := by
  let t := Ramp.White.table hν X
  have hh := Ramp.reveal t.ssa (truth_read B Y) (truth A) (truth ∅)
  rw [t.exact_cost] at hh
  have hf := Recovery.Layer.fee hν (h.2.1.mono_left hy.1) X
  apply hh.trans
  refine add_le_add hf ?_
  rwa [show truth ∅ = ∅ by simp [Ramp.truth], empty_union]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Screen
end
