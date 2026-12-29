module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen.Series
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! A bounded white panel on the separating cubes screens the two
records in the critical free state with the plane record also known. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen

open Filter Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian Scaling.Equator.Window
open Ramp (Panel truth)
open Recovery.Block.Screen (region clip cost Transfer Separates)

variable {ν : Ramp.Channel.State}

def Uniform (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ m : ℕ, ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
    ∀ᶠ r : ℕ in atTop, ∀ T : Finset Site, T.card ≤ m →
      ∀ Z : Finset Site, Rectangular T r Z →
      ∃ Y : Panel, Y.Fits (region T (2*r)) L ∧ ∀ A B D : Finset Site,
        Separates T r A B D →
        cmi (Ramp.White.table hν (boxSum ν r)).H (truth B) (truth Z ∪ Y.read) (truth A) ≤ ε

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hc : Transfer ν)
    (hs : Offer ν) : Uniform hν := by
  obtain ⟨M,hM,h⟩ := hc
  intro m ε hε
  let e := ε / ((m:ℝ)+1) / M
  have he : 0 < e := by positivity
  obtain ⟨L,hL,hf⟩ := hs m e he
  refine ⟨L,hL,?_⟩
  filter_upwards [h,hf] with r hr hg
  intro T ht Z hz
  obtain ⟨Y,hY,hc⟩ := hg T ht Z hz
  refine ⟨Y,hY,?_⟩
  intro A B D hd
  refine close hν hd ?_
  have hp (c) (hc' : c ∈ T) (U) (hu : U ⊆ T) :
      cost ν (boxSum ν r) c r ((Z ∪ region U r) ∩ move c (box (2*r)))
        (clip Y (move c (box (2*r)))) ≤ M * e := by
    have hw := hr c ((Z ∪ region U r) ∩ move c (box (2*r))) inter_subset_right
      (clip Y (move c (box (2*r)))) inter_subset_right
      (fun _ hi => (hY.2 _ (mem_inter.mp hi).1).1)
    exact hw.trans (mul_le_mul_of_nonneg_left (hc c hc' U hu) hM.le)
  refine (chain hν hd.2.1 hp).trans ?_
  refine (mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ (m:ℝ)+1 from
    (Nat.cast_le.mpr ht).trans (le_add_of_nonneg_right zero_le_one)) (mul_pos hM he).le).trans_eq ?_
  rw [show M * e = ε / ((m:ℝ)+1) from mul_div_cancel₀ _ hM.ne', mul_div_cancel₀ _ (by positivity)]

theorem free (hν : IsFreeBoundaryState betaChi ν) : Uniform hν :=
  uniform hν (Recovery.Block.Transfer.bound hν Current.bounded_twist)
    (offer (Ramp.Shell.average_free hν))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Screen
end
