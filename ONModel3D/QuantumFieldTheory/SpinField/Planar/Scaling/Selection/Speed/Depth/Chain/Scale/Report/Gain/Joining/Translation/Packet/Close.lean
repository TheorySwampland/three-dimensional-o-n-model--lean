module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Transport

/-! A comparison at order a on the input table gives a comparison at order a minus the exact number of occupied positions. -/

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

def Close (m : ℕ) (H : ℝ) (N j a : ℕ) (D : Finset (Finset Site))
    (b b' : ℂ → Reading) (E : ℝ) :=
  ∀ T ∈ packets H D, inside (support T) (central m N j) → ∀ i, i+size T ≤ a →
    |jet (fun t => b t T) i - jet (fun t => b' t T) i| ≤ E

theorem Close.shift (h : Close m H N j a D b b' E)
    (g : Geometry m H r u δ) (hj : j < N/2) (he : 0 ≤ E)
    (hD : available (lattice H) (title m) (labels H U j) M ⊆ D)
    (hv : V ∈ active m H (labels H U j) D M a)
    (hs : inside (support V) (central m N j))
    (ht : T ∈ packets H (remainder m H U j M V))
    (hy : inside (support T) (central m N (j+1))) (hi : i+size T ≤ a-size V)
    (c : Choice m H (labels H U j) T) :
    |shifted b V T (assemble c) i - shifted b' V T (assemble c) i| ≤ E := by
  have hc : ∀ X ∈ labels H U j, Connected H X := fun _ => piece_connected g.positive.le
  have hp := assembled g (mem_packets.mp ht).2 c
  have hd := contained_choice g hp hj (by rw [assemble_output]; exact hy)
  have hn := (union_iff g hD (assembled_available ht c)).mpr
    ⟨(mem_active.mp hv).2.1,hp⟩
  rw [shifted,shifted]
  split
  · refine h _ hn ?_ _ ?_
    · intro x hx
      obtain ⟨X,hX,hx⟩ := mem_support.mp hx
      rcases mem_union.mp hX with hX|hX
      · exact hs x (subset_support hX hx)
      exact hd x (subset_support hX hx)
    · have hw := choice_degree hc (active_packet hv) ht c
      have ha := (mem_active.mp hv).2.2
      unfold exponent at *
      omega
  rwa [sub_zero,abs_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
