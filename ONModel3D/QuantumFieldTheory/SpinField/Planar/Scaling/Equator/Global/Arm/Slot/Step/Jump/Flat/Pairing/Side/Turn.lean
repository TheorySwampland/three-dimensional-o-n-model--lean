module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Pairing.Side.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Erase.Limit
import Mathlib.Tactic.Linarith

/-! Reflect in the horizontal direction and place the seam midpoint
at the origin. Three exceptional lines are removed before comparing
the half-open columns of the two sweeps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Slot (charge)

variable {S : Finset Sweep.Site → ℝ} {b R e l r H W M δ K : ℝ}

open scoped ComplexConjugate

def sideMap (R e : ℝ) (z : ℂ) := Complex.mk (-(11*R/10)) e + conj z

theorem side_motion (R e : ℝ) :
    ∃ (v : ℂ) (a : Circle), ∀ z, sideMap R e z = v + rotation a (conj z) :=
  ⟨Complex.mk (-(11*R/10)) e,1,fun _ => by simp [sideMap]⟩

theorem side_band (R e l : ℝ) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ upper l R e ↔
      sideMap R e z ∈ Erase.Y (l+11*R/10) (R/10) e := by
  filter_upwards [Front.avoid_im e,Front.avoid_im 0] with z he h₀
  simp only [upper,sideMap,Erase.Y,mem_ofPred_eq,mem_Ioo,mem_Ico,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im]
  grind

theorem side_step (R e l H : ℝ) (he' : 0 < e) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ upper l (6*R/5) H \ upper l R e ↔
      sideMap R e z ∈ Erase.D_H (l+11*R/10) (R/10) (R/10) 0 e (H-e) := by
  filter_upwards [Front.avoid_im e,Front.avoid_im 0] with z he h₀
  simp only [upper,sideMap,Erase.D_H,Erase.D,Erase.height,mem_ofPred_eq,Set.mem_sdiff,mem_inter_iff,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  split <;> grind

theorem side_arm (R e l H M : ℝ) (hr : 0 < R) (hl : R < l) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∈ upper l M H \ upper l (6*R/5) H ↔
      sideMap R e z ∈ Erase.U (R/10) (M-11*R/10) e (H-e) := by
  filter_upwards [Front.avoid_im 0] with z h₀
  simp only [upper,sideMap,Erase.U,mem_ofPred_eq,Set.mem_sdiff,mem_Ioo,mem_Ico,
    Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im]
  grind

theorem side_erase (hs : StripEntropy S b) (hφ : Inner.FlipInvariant S) (hr : 0 < R)
    (hl : R < l) (hm : 6*R/5 < M) (he : 0 < e) (hh : e < H) :
    north S R e l (6*R/5) H - north S R e l M H ≤
      charge S (Erase.Y (l+11*R/10) (R/10) e)
        (Erase.D_H (l+11*R/10) (R/10) (R/10) 0 e (H-e))
        (Erase.U (R/10) (M-11*R/10) e (H-e)) := by
  refine (north_widen hs hl (by linarith only [hr] : R < 6*R/5) hm hh).trans_eq ?_
  exact motion_charge hφ hs.translate (side_motion R e) (window_upper ..)
    ((window_upper ..).sdiff (window_upper ..)) ((window_upper ..).sdiff (window_upper ..))
    (Erase.window_Y ..) (Erase.window_D_H ..) (Erase.window_U ..)
    (side_band R e l) (side_step R e l H he) (side_arm R e l H M hr hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Pairing
end
