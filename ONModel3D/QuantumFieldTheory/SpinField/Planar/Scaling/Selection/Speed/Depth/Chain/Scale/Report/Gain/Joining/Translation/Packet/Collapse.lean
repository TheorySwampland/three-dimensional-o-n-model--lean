module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Degree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Transfer arbitrary stripped readings through the same finite lists of separated components, with no division by the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}



variable {t : ℂ} {f g : Reading} {w : Finset Site → ℂ}

def restore (t : ℂ) (f : Reading) : Reading := fun D => t^(size D) * f D

def collapse (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (t : ℂ) (f : Reading) : Reading :=
  fun T => ∑ c : Choice m H S T, t^(size (assemble c) - size T) * f (assemble c)

def append (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (t : ℂ) (w : Finset Site → ℂ)
    (f : Reading) (V : Finset (Finset Site)) : Reading :=
  fun T => (scale w V)⁻¹ * ∑ c : Choice m H S T,
    t^(size (V ∪ assemble c) - (size V + size T)) * f (V ∪ assemble c)

theorem collapse_transfer (hs : ∀ X ∈ S, Connected H X) :
    Transfer m H S P (restore t f) (restore t (collapse m H S t f)) := by
  intro T hT
  rw [restore,collapse,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [restore,← mul_assoc,← pow_add,Nat.add_sub_of_le (choice_size hs (mem_packets.mp hT).2 c)]

theorem append_branch (hs : ∀ X ∈ S, Connected H X) (hw : ∀ X, w X ≠ 0) :
    Branch m H S D P M (restore t f) (weight w t)
      (fun V => restore t (append m H S t w f V)) := by
  intro V _ hv T ht
  have hn : scale w V ≠ 0 := prod_ne_zero_iff.mpr fun X _ => hw X
  dsimp only
  rw [weight_prod,restore,append,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have he := choice_degree hs (mem_packets.mp hv).2 ht c
  rw [restore,show t^(size (V ∪ assemble c)) =
    t^size V * t^size T * t^(size (V ∪ assemble c) - (size V + size T)) by
      rw [← pow_add,← pow_add,Nat.add_sub_of_le he]]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
