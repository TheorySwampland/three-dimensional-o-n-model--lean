module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board.Focus

/-! Distribute independent finite sums and signed coefficients through the two physical products in their original site ordering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Network Network.Flow Finset Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Initial.Place (Valid Invariant act)
open Initial (Tested)
open Placement (shift center_shift last_shift hole_shift)
open Mark.Tree (nodes mem_nodes nodes_join)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Layout)
open Symmetry.Cube (Away Cover probe)
open Exterior (Reading Separation)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v w r s γ : ℝ} {η : Wide} {o : F.Tables}
    {X Y Z : Finset Site} {O : Family}

set_option maxHeartbeats 900000
open Register (lattice Packet)
open Translation.Packet (packets mem_packets)
open Translation.Vacuum (distant)
open Parent (Length Entries)
open Cluster (Scheme)
variable {H δ : ℝ} {m n : ℕ} {A : Type} [Fintype A]
    {D : Finset (Finset Site)} {U B : Finset Site}
    (g : Scheme F u r H δ m n) (l : Length F u r δ)

local notation "v₀" => r*(1/2+δ)
open Roster (Words pull)
open Raise (Touched)
open Function (update)
open Exterior (Separate)
variable (η : Wide) (hB : B ⊆ U) (hd : D ∈ packets H (available H U B))
    (old : Words A B → Space F (r*(1/2+δ)) r B)
    (d : Entries A F (r*(1/2+δ)) r) (W : A → Mass F u)
    {T : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    (hT : Reading η o O T) (hO : Separation F (r*(1/2+δ)) r U O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

local notation "D₀" => (And.right (mem_packets.mp hd))
local notation "Z₀" => vacant U B D
local notation "Y₀" => Cluster.site (And.right (mem_packets.mp hd))

variable {I : Type} [Fintype I] [DecidableEq I] {J : Type} [Fintype J] [DecidableEq J]
    {P : J → Type} [∀ j, Fintype (P j)]
    {E : I → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem slots (e : I ≃ J) (a : ∀ i, P (e i) → E i)
    (L : ContinuousMultilinearMap ℝ E G) :
    L (fun i => ∑ j, a i j) = ∑ b : ∀ j, P j, L (fun i => a i (b (e i))) := by
  rw [L.map_sum (α := fun i => P (e i)) a]
  symm
  refine Fintype.sum_equiv (Equiv.piCongrLeft P e).symm _ _ fun b => ?_
  simp only [Equiv.piCongrLeft_symm_apply]

theorem weighted_slots (e : I ≃ J) (a : ∀ i, P (e i) → E i)
    (p : ∀ j, P j → ℝ) (L : ContinuousMultilinearMap ℝ E G) :
    L (fun i => ∑ j, p (e i) j • a i j) =
      ∑ b : ∀ j, P j, (∏ j, p j (b j)) • L (fun i => a i (b (e i))) := by
  rw [slots (P := P) e (fun i j => p (e i) j • a i j)]
  refine sum_congr rfl fun b _ => ?_
  rw [L.map_smul_univ (fun i => p (e i) (b (e i))) (fun i => a i (b (e i)))]
  exact congrArg (· • _) (Fintype.prod_equiv e _ (fun j => p j (b j)) (fun _ => rfl))

variable (a₀ : Space F (r*(1/2+δ)) r B)
    (x : ∀ i, Space F (r*(1/2+δ)) r (Cluster.site (mem_packets.mp hd).2 i))
    (y : ∀ j, Space F (r*u) r {position (vacant U B D) j})

theorem focus_left
    {R : ↥D → Type} [∀ i, Fintype (R i)]
    (k : ∀ i, R ((D₀).enumerate i) → Space F (v₀) r (Y₀ i)) (p : ∀ i, R i → ℝ) :
    focus g l η hB hd a₀ (fun i => ∑ j, p ((D₀).enumerate i) j • k i j) y =
      ∑ b : ∀ i, R i, (∏ i, p i (b i)) •
        focus g l η hB hd a₀ (fun i => k i (b ((D₀).enumerate i))) y := by
  unfold focus
  rw [weighted_slots (D₀).enumerate k p]
  simp only [RoomFor.glue,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply]

theorem focus_plain
    {R : ↥D → Type} [∀ i, Fintype (R i)]
    (k : ∀ i, R ((D₀).enumerate i) → Space F (v₀) r (Y₀ i)) :
    focus g l η hB hd a₀ (fun i => ∑ j, k i j) y =
      ∑ b : ∀ i, R i, focus g l η hB hd a₀ (fun i => k i (b ((D₀).enumerate i))) y := by
  unfold focus
  rw [slots (D₀).enumerate k]
  simp only [RoomFor.glue,map_sum,_root_.sum_apply]

theorem focus_right
    {R : ↥(Z₀) → Type} [∀ i, Fintype (R i)]
    (k : ∀ i, R ((Z₀).equivFin.symm i) → Space F (r*u) r {position Z₀ i})
    (p : ∀ i, R i → ℝ) :
    focus g l η hB hd a₀ x (fun i => ∑ j, p ((Z₀).equivFin.symm i) j • k i j) =
      ∑ b : ∀ i, R i, (∏ i, p i (b i)) •
        focus g l η hB hd a₀ x (fun i => k i (b ((Z₀).equivFin.symm i))) := by
  unfold focus
  rw [weighted_slots (Z₀).equivFin.symm k p]
  simp only [RoomFor.glue,map_sum,map_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
