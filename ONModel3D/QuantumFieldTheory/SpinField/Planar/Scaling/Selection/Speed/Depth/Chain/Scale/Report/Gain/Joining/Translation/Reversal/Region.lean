module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Funded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Address
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Location
import Mathlib.Tactic.Positivity

/-! An exact image at each height preserves all parent addresses and contracts a large outer zone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

open Translation.Packet (inside contains Interior)
open Placement (ancestor)
open Block (width)
local notation "base" => (width m:ℝ)

def region (m : ℕ) (X : Finset Site) (j : ℕ) := X.image (ancestor m (j-1))

theorem ancestor_last (m j : ℕ) (x : Site) :
    ancestor m (j+1) x = Block.index 0 m (ancestor m j x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact ih (Block.index 0 m x)

theorem region_succ (m : ℕ) (X : Finset Site) (hj : 1 ≤ j) :
    region m X (j+1) = (region m X j).image (Block.index 0 m) := by
  rw [region,region,image_image,Nat.add_sub_cancel]
  refine image_congr fun x _ => ?_
  exact (show ancestor m j x = _ from (by
    simpa only [Nat.sub_add_cancel hj,Function.comp_apply] using ancestor_last m (j-1) x))

theorem region_plain {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    (Z : Tilt A) (m N : ℕ) (H : ℝ) :
    Packet.Plain m H (region m Z.zone) N Z := by
  refine ⟨?_,fun j hj _ => (region_succ m _ hj).symm.subset⟩
  simp [region,ancestor]

theorem contracts (geo : Geometry m H r u δ) (x : Site)
    (hx : ‖x‖ ≤ ((m:ℝ)+1)*2^N) : ‖ancestor m N x‖ ≤ (m:ℝ)+1 := by
  induction N generalizing x with
  | zero => simpa [ancestor] using hx
  | succ N ih =>
    rw [ancestor]
    apply ih
    refine Packet.shrink geo ?_ ?_
    · exact (le_add_of_nonneg_right zero_le_one).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
    rwa [pow_succ,← mul_assoc,mul_comm _ (2:ℝ)] at hx

theorem region_count (geo : Geometry m H r u δ)
    (hx : Packet.inside X (((m:ℝ)+1)*2^N)) :
    (region m X (N+1)).card ≤ (box (m+1)).card := by
  refine card_le_card ?_
  intro z hz
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
  rw [Critical.mem_box_norm,Nat.cast_add,Nat.cast_one]
  exact contracts geo x (hx x hx')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
