module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Average.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Kernel
import Mathlib.Tactic.Ring
/-! The normalization is linear in the surviving observation. Compare only packets allowed by the incoming mask. -/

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

def Equals (H : ℝ) (D : Finset (Finset Site)) (b : Reading) (α : ℂ)
    (S : Finset ι) (c : ι → ℂ) (f : ι → Reading) (β : ℂ) :=
  ∀ T ∈ packets H D, α * b T = ∑ i ∈ S, c i * (β * f i T)

theorem Equals.normal (h : Equals H D b α S₀ c f β)
    (hH : 0 ≤ H) (z : Reading) (t : ℂ) (T : Finset (Finset Site)) :
    α * markedAt H t z D b T = ∑ i ∈ S₀, c i * (β * markedAt H t z D (f i) T) := by
  have he (A : Finset Site) :
      α * table H (mask D b) A = ∑ i ∈ S₀, c i * (β * table H (mask D (f i)) A) := by
    simp only [table,mask]
    by_cases hh : Translation.Reversal.split H A ⊆ D
    · simp only [ite_eq_left hh]
      exact h _ (mem_packets.mpr ⟨hh,split_packet hH A⟩)
    simp only [ite_eq_right hh,mul_zero,sum_const_zero]
  simp only [markedAt,normalizedPacket,columns t _ _ (Subset.refl (support T)),smul_eq_mul,mul_sum]
  rw [sum_comm (s := S₀)]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_left_comm α,he,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem Equals.child (h : Equals H D b α S₀ c f β) (hH : 0 ≤ H)
    (z : Reading) (t d : ℂ) (V : Marked) :
    Equals H P (Translation.Reversal.Average.child m H S D t z b V) (α*d) S₀ c
      (fun i => Translation.Reversal.Average.child m H S D t z (f i) V) (β*d) := by
  intro T _
  simp only [Translation.Reversal.Average.child,Translation.Reversal.Average.pass,mul_sum]
  rw [sum_comm (s := S₀)]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_assoc α,mul_left_comm α,mul_left_comm α,h.normal hH,mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Fair
end
