module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.History
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Pay for a chosen packet before testing its descendants. Masking out disallowed subregions only reduces the sum of absolute coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry)
open Turn.Draw (Marked output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

open Translation.Reversal.Average (child)
open Translation.Packet (Choice assemble within assembled assemble_output disjoint_choice)


open Translation.Reversal.Average (rise descend Legal)
open Translation.Reversal.Average (branches remainder nextMark)
open Translation.Packet (scale)
variable {U : ℕ → Finset Site} {j N : ℕ} {z b : Reading}
    {w : ℕ → Finset Site → ℂ} {α : ℂ}

open Translation.Reversal (raw raw_nonneg row column feeAt lastCost)
open Translation.Packet (weight)

variable {C K L D₀ B y : ℝ} {M₀ : Finset Site} {b₀ : Reading} {y₀ : ℝ}

theorem charge (h : Priced m H U N t z C K L D₀)
    (hj : j < N) (hv : V ∈ packets H (labels H U (j+1)))
    (hy : 0 ≤ y) (hα : ‖α‖ * y ≤ B/4) :
    (∑ A ∈ selection H V D,
      ‖(α * (scale (feeAt L D₀ (j+1)) V)⁻¹) *
        column t (gas H (rise m H U z t j)) (support V) A‖ *
          (4*(y*raw H C K (j+1) A))) ≤ B := by
  let P := scale (feeAt L D₀ (j+1)) V
  have he : (∏ X ∈ V, ‖feeAt L D₀ (j+1) X‖) = ‖P‖ := by unfold P scale; rw [norm_prod]
  have hu := (h j hj V hv).trans_eq he
  have hs : (∑ A ∈ selection H V D,
      ‖column t (gas H (rise m H U z t j)) (support V) A‖ *
        raw H C K (j+1) A) ≤ ‖P‖ :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => mul_nonneg (norm_nonneg _) raw_nonneg)) hu
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)] at hα
  refine le_trans ?_ hα
  by_cases hP : P = 0
  · change (∑ A ∈ selection H V D, ‖α * P⁻¹ * _‖ * _) ≤ _
    simp only [hP,inv_zero,mul_zero,zero_mul,norm_zero,sum_const_zero]
    positivity
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ ‖α‖*‖P‖⁻¹*(4*y) by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · rw [mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    simp only [P,norm_mul,norm_inv]
    ring
  have hn := norm_ne_zero_iff.mpr hP
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
