module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Change
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Finite linear combinations of physical traces can be taken before the next branch. The total charge is their absolute sum. -/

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

open Translation.Reversal (column columns markedAt mask)
variable {ι : Type} {S₀ : Finset ι} {c : ι → ℂ} {f : ι → Reading}
    {β : ℂ} {B : ℝ} {y : ι → ℝ} {cost : Finset Site → ℝ}

theorem combine (hH : 0 ≤ H) (hp : ∀ X, 0 ≤ cost X)
    (h : Equals H D b α S₀ c f β)
    (hy : (∑ i ∈ S₀, ‖c i‖ * y i) ≤ B)
    (hf : ∀ i ∈ S₀, Translation.Reversal.Average.Final m H U t z w cost (y i) j M D (f i) β N) :
    Translation.Reversal.Average.Final m H U t z w cost B j M D b α N := by
  induction N generalizing j M D α β b f with
  | zero =>
    rw [Translation.Reversal.Average.Final]
    intro T hT
    have hm : α * Translation.Packet.restore t b T =
        ∑ i ∈ S₀, c i * (β * Translation.Packet.restore t (f i) T) := by
      simp only [Translation.Packet.restore]
      rw [mul_left_comm α,h T hT,mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [hm]
    refine (norm_sum_le ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy
      (by norm_num : (0:ℝ) ≤ 4)) (prod_nonneg fun i _ => hp i))
    rw [sum_div,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have ha := hf i hi
    rw [Translation.Reversal.Average.Final] at ha
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (ha T hT) (norm_nonneg _)).trans_eq (by ring)
  | succ N ih =>
    rw [Translation.Reversal.Average.Final]
    intro V hV
    refine ih (h.child hH _ _ _ V) ?_
    intro i hi
    have ha := hf i hi
    rw [Translation.Reversal.Average.Final] at ha
    exact ha V hV

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
