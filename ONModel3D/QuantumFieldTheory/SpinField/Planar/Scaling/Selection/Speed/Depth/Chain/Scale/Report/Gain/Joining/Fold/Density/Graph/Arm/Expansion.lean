module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Open

/-! Expand the inner endpoint over the complete printed list before
taking its reading. Both products in a centered insertion are kept
under the same measured functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb

open Network Network.Flow Network.Flow.Mark Finset PowerSeries
open WordJet (Direction)
open Reconcile
open scoped Classical

variable {Ω κ : Type} [Fintype Ω] [Fintype κ] [DecidableEq κ]
    {b : Book κ} {F : Frame κ} {S : Relay.System Ω κ} {V : Leg → Ω → Direction}
    {g : Sphere} {i l n : ℕ}

def piece (b : Book κ) (F : Frame κ) (L : Space Direction →ₗ[Direction] Direction)
    (g : Sphere) (l : ℕ) (w : Fin F.ends.count) :=
  Dynamic.packet b L (Dynamic.dual b L) F.ratio (F.sink l g)
    (word Direction ((F.ends.inner w).at F.ends.unit (F.sink (l+1) g))) l

local notation "L" => reader S.law V

theorem Mounted.expand (h : Mounted b F S V g n) (he : F.ends = b.ends)
    (hn : i+1+l = n) (X : Space Direction) (a : κ) :
    S.arm (place V X) i n a =
      ∑ w, C (F.ends.right a w) * L (X * piece b F L g l w) := by
  have hf : b.front Direction (F.sink (l+1) g) a =
      ∑ w, C (F.ends.right a w) • word Direction
        ((F.ends.inner w).at F.ends.unit (F.sink (l+1) g)) := by
    rw [he,b.front_eq]
    rfl
  have h₁ := h.between hn
  rw [Relay.System.arm,← (h.base hn).front,hf,← hn,map_sum,map_sum,map_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [map_smul,map_smul,map_smul,smul_eq_mul,pairing_packet h₁]
  rfl

theorem Mounted.centered (h : Mounted b F S V g n) (he : F.ends = b.ends)
    (hn : i+1+l = n) (X : Space Direction) (a : κ) :
    S.arm (place V X - fun _ => S.law.law (place V X)) i n a =
      ∑ w, C (F.ends.right a w) * (L (X * piece b F L g l w) - L X * L (piece b F L g l w)) := by
  rw [← place_center,h.expand he hn]
  refine sum_congr rfl fun w _ => ?_
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb
end
