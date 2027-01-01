module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Walk

/-! The derivative of a marked transition uses the unpriced table only at surviving lower orders. -/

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

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Filter
local notation "base" => (width m : ℝ)
variable {N : ℕ} {x : Site}

variable {S' : Finset (Finset Site)} {y : Site}

variable {b b' : ℂ → Reading} {a i : ℕ} {E : ℝ}

theorem pass_eq (g : Geometry m H r u δ) (hj : j < N/2)
    (hu : contains (U j) (central m N j)) (hu' : contains (U' j) (central m N j))
    (ht : inside (support T) (central m N (j+1))) :
    (fun t => pass m H (labels H U j) b V t T) =
      (fun t => pass m H (labels H U' j) b V t T) := by
  funext t
  exact central_sum g hj hu hu' ht
    (fun Q => t^(size (V ∪ Q) - (size V + size T)) * b t (V ∪ Q))

def exponent (V T Q : Finset (Finset Site)) := size (V ∪ Q) - (size V + size T)

def shifted (b : ℂ → Reading) (V T Q : Finset (Finset Site)) (i : ℕ) :=
  if exponent V T Q ≤ i then jet (fun z => b z (V ∪ Q)) (i-exponent V T Q) else 0

theorem pass_jet (hb : RegularTable b 0) (i : ℕ) :
    jet (fun t => pass m H S b V t T) i =
      ∑ c : Choice m H S T, shifted b V T (assemble c) i := by
  let F (c : Choice m H S T) := (fun t : ℂ => t^exponent V T (assemble c)) *
    (fun t => b t (V ∪ assemble c))
  have he : (fun t => pass m H S b V t T) = ∑ c, F c := by
    funext t
    rw [Finset.sum_apply]
    rfl
  rw [he,jet_sum _ F (fun _ _ => (analyticAt_id.pow _).mul (hb _))]
  exact sum_congr rfl fun c _ => Attach.shift_order (hb _) _ _

theorem assembled_available
    (ht : T ∈ packets H (distant (lattice H) P (M ∪ output m V))) (c : Choice m H S T) :
    assemble c ⊆ available (lattice H) (title m) S (M ∪ output m V) := by
  rw [available_iff,assemble_output]
  refine ⟨within c,fun x hx => ?_⟩
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  exact (mem_filter.mp ((mem_packets.mp ht).1 hX)).2 x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
