module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Slot
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator

/-! Sum the marked energy and the central test independently. A known
test contributes nothing to any marked response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {X I : Type} [Fintype X]

theorem response_known (p : Law X) {u : X → I} {G : X → ℝ}
    (h : Sees u G) (n : ℕ) (D : X → ℝ) :
    Fibre.response p u (n+1) D G = 0 := by
  funext x
  have he : (fun y : ↥(fibre u x) => G y.val) = G x • (1 : ↥(fibre u x) → ℝ) := by
    funext y
    rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one]
    exact h ((mem_filter.mp y.property).2)
  rw [Fibre.response,Fibre.series,he,Meet.Correction.response_smul,
    Meet.Taylor.response_one,map_smul,PowerSeries.coeff_one]
  simp

theorem singleSlot_known (p : Law X) {u : X → I} {G : X → ℝ}
    (h : Sees u G) (n : ℕ) (D W : X → ℝ) :
    singleSlot p u n D W G = 0 := by
  simp [singleSlot,response_known p h]

def slotLeft (p : Law X) (u : X → I) (n : ℕ) (D G : X → ℝ) :
    (X → ℝ) →+ (X → ℝ) :=
  AddMonoidHom.mk' (fun W => singleSlot p u n D W G)
    (fun W V => singleSlot_add p u n D W V G)

theorem singleSlot_test (p : Law X) (u : X → I) (n : ℕ) (D W G H : X → ℝ) :
    singleSlot p u n D W (G+H) = singleSlot p u n D W G + singleSlot p u n D W H := by
  simp only [singleSlot,← responseLinear_apply,map_add,add_sub_add_comm,smul_add,sum_add_distrib]

def slotRight (p : Law X) (u : X → I) (n : ℕ) (D W : X → ℝ) :
    (X → ℝ) →+ (X → ℝ) :=
  AddMonoidHom.mk' (singleSlot p u n D W) (singleSlot_test p u n D W)

theorem singleSlot_left_sum {J : Type} (p : Law X) (u : X → I) (n : ℕ) (D G : X → ℝ)
    (S : Finset J) (W : J → X → ℝ) :
    singleSlot p u n D (fun x => ∑ j ∈ S, W j x) G =
      fun x => ∑ j ∈ S, singleSlot p u n D (W j) G x := by
  rw [show (fun x => ∑ j ∈ S, W j x) = ∑ j ∈ S, W j from funext fun _ => (Finset.sum_apply ..).symm]
  exact (map_sum (slotLeft p u n D G) W S).trans (funext fun _ => Finset.sum_apply ..)

theorem singleSlot_right_sum {J : Type} (p : Law X) (u : X → I) (n : ℕ) (D W : X → ℝ)
    (S : Finset J) (G : J → X → ℝ) :
    singleSlot p u n D W (fun x => ∑ j ∈ S, G j x) =
      fun x => ∑ j ∈ S, singleSlot p u n D W (G j) x := by
  rw [show (fun x => ∑ j ∈ S, G j x) = ∑ j ∈ S, G j from funext fun _ => (Finset.sum_apply ..).symm]
  exact (map_sum (slotRight p u n D W) G S).trans (funext fun _ => Finset.sum_apply ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
