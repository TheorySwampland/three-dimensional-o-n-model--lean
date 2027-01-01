module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Region
import Mathlib.Tactic.Positivity

/-! The inner window uses the observation scale, independent of the depth needed to compress the exterior. -/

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

theorem region_contains (hi : contains X (base^n/8)) (hj : j ≤ n) :
    contains (X.image (ancestor m j)) (base^(n-j)/8) := by
  induction j with
  | zero => simpa [ancestor] using hi
  | succ j ih =>
    intro y hy
    have hh : Block.center 0 m y ∈ Block.tile 0 m y := by
      rw [Block.tile,Block.mem_move_box,sub_self,norm_zero]
      exact Nat.cast_nonneg _
    have he : ‖Block.center 0 m y‖ ≤ base^(n-j)/8 := by
      rw [Packet.center_norm,show n-j = n-(j+1)+1 by omega,pow_succ',mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hy (by positivity)
    obtain ⟨x,hx,hx'⟩ := mem_image.mp (ih (by omega) _ he)
    exact mem_image.mpr ⟨x,hx,by rw [ancestor_last,hx',Block.mem_tile.mp hh]⟩

theorem region_interior (geo : Geometry m H r u δ) (hi : contains X (base^n/8)) :
    Packet.Interior m n (region m X) := by
  intro j hj hj' x hx
  refine region_contains hi (show j-1 ≤ n by omega) x (hx.trans ?_)
  exact div_le_div_of_nonneg_right (pow_le_pow_right₀
    ((by norm_num : (1:ℝ) ≤ 3).trans geo.broad) (by omega)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
