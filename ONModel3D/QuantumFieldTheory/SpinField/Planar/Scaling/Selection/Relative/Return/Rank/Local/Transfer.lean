module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Local.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Local.Barrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer

/-! A local box information estimate transferred to a finite volume
whose complete window contains that box. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy Filter
open NonGaussian
open Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report
open LayerBridge.Surface (InRegion)
open Ramp.Budget.Trial.Relay (FreeExterior)
open Ramp.Budget.Trial.Relay.Collar (Dominates dominates_box)
open Recovery.Block.Transfer (white local_updates)
open Ramp (neighbor_ball)
open scoped Classical

theorem finite_box_information {ν : Ramp.Channel.State} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop, ∀ (c : Site) (η : Ramp.Channel.State)
      (U J P Q : Finset Site),
      FreeExterior η (move c (box (20*r))) →
      InRegion betaChi U η → neighborhood (move c (box (2*r))) ⊆ U →
      J ⊆ U → P ⊆ move c (box r) → Q ⊆ U → Disjoint (move c (box (2*r))) Q →
      (∃ K : Finset (Site × Site), K.card ≤ 343 ∧ J ∩ move c (box (2*r)) = K.biUnion Layer.rect) →
      Layer.cmi η J P Q ≤ C := by
  obtain ⟨C,hC,hbox⟩ := box_information hν
  obtain ⟨M,hM,hcut⟩ := Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  refine ⟨M*C,mul_pos hM hC,?_⟩
  filter_upwards [hbox,eventually_ge_atTop 1] with r hBox hr c η U J P Q hη hRegion hN hJ hP hQ hSep hRect
  let T := move c (box (2*r))
  let W := neighborhood T \ T
  let J₀ := J ∩ T
  let Y : Ramp.Panel := ⟨∅, 0⟩
  let μ := Recovery.Block.Screen.localLaw c r
  have hP₀ : P ⊆ T :=
    hP.trans (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  have hJ₀ : J₀ ⊆ T := inter_subset_right
  have hReg : InRegion betaChi (neighborhood T) η :=
    fun S hS => hRegion S (hS.trans hN)
  have hLoc : InRegion betaChi (neighborhood T) μ := local_updates c hr
  have hdom : Dominates η μ (move c (box (5*r))) M := by
    have he : FreeExterior η (move c (box (4*(5*r)))) := by
      simpa only [show 4*(5*r) = 20*r by omega, μ, Recovery.Block.Screen.localLaw] using hη
    have h := dominates_box (by omega : 1 ≤ 5*r) hM (hcut (5*r) (by omega)) he
    simpa only [show 4*(5*r) = 20*r by omega, μ, Recovery.Block.Screen.localLaw] using h
  have hv : neighborhood T ⊆ move c (box (5*r)) :=
    (neighbor_ball _ _).trans (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  have h := white (boxSum ν r) hM.le hReg hLoc hv hdom hP₀ hJ₀
    (Y := Y) (empty_subset T)
  simp only [Y,Ramp.Panel.read,image_empty,union_empty] at h
  have hT := subset_neighborhood T
  have h₁ := (through_wall hRegion hN hJ hP₀ hQ hSep).trans
    ((white_true_cost hReg (boxSum ν r) (hJ₀.trans hT) (hP₀.trans hT) sdiff_subset).ge.trans h)
  have h₇ : neighborhood T ⊆ move c (box (7*r)) :=
    hv.trans (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  exact h₁.trans (mul_le_mul_of_nonneg_left
    (hBox c J₀ P W (hJ₀.trans (hT.trans h₇)) hRect hP
      (sdiff_subset.trans h₇) sdiff_disjoint) hM.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank
