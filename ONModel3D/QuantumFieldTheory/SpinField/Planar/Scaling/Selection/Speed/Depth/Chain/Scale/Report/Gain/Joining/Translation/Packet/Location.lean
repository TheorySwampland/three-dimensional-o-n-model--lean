module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Shared
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed interior box contains the marked sets at all following layers. Fine outputs are mapped twice, once to a title and once into the next register. -/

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
variable {S' D' : Finset (Finset Site)} {U U' : Finset Site} {B : ℝ}

def inside (M : Finset Site) (B : ℝ) := ∀ x ∈ M, ‖x‖ ≤ B

def contains (U : Finset Site) (B : ℝ) := ∀ x : Site, ‖x‖ ≤ B → x ∈ U

theorem center_norm (m : ℕ) (x : Site) :
    ‖Block.center 0 m x‖ = (width m:ℝ)*‖x‖ := by
  simpa [Block.center] using Block.center_dist 0 m x 0

theorem fringe_inside (h : inside M B) (m : ℕ) (H : ℝ) (k : ℕ) :
    inside (fringe m H k M) (width m*B + radius m H k) := by
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp hx
  have hh := (Block.mem_move_box ..).mp he
  have hn := norm_le_norm_sub_add x (Block.center 0 m y)
  rw [center_norm] at hn
  linarith only [hh,hn,mul_le_mul_of_nonneg_left (h y hy) (Nat.cast_nonneg (α := ℝ) (width m))]

theorem inside.subset (h : inside M B) (h' : contains U B) : M ⊆ U :=
  fun _ hx => h' _ (h _ hx)

theorem parent_bound {x y : Site} (h : x ∈ Block.tile 0 m y) :
    (width m:ℝ)*‖y‖ ≤ ‖x‖ + m := by
  have he := Block.tile_dist h
  rw [dist_comm,dist_eq_norm] at he
  rw [← center_norm,add_comm]
  exact (norm_le_norm_sub_add _ x).trans (add_le_add he le_rfl)

theorem shrink (g : Geometry m H r u δ) (hb : m ≤ B) {x : Site} (hx : ‖x‖ ≤ 2*B) :
    ‖Block.index 0 m x‖ ≤ B := by
  have hn := (Nat.cast_nonneg (α := ℝ) m).trans hb
  apply le_of_mul_le_mul_left _ ((by norm_num : (0:ℝ)<3).trans_le g.broad)
  exact (parent_bound (Block.index_mem 0 m x)).trans (by
    linarith only [hx,hb,mul_le_mul_of_nonneg_right g.broad hn])

theorem output_bound (g : Geometry m H r u δ) (hb : (radius m H k:ℝ) + m ≤ B)
    (hm : inside M B) (h : V ∈ active m H S D M k) : inside (output m V) (2*B) := by
  intro y hy
  obtain ⟨x,hx,he⟩ := (active_packet h).root hy
  have hn := (fringe_inside hm m H k) x (support_subset g.positive.le h hx)
  have hp : 0 ≤ B := by exact le_trans (by positivity) hb
  apply le_of_mul_le_mul_left _ ((by norm_num : (0:ℝ)<3).trans_le g.broad)
  exact (parent_bound he).trans (by linarith only [hn,hb,mul_le_mul_of_nonneg_right g.broad hp,hp])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
