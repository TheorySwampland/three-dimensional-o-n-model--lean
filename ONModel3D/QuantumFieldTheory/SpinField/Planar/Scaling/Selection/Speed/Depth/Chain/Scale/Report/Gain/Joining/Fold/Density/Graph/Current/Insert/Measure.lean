module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Term
import Mathlib.Tactic.Ring

/-! Expose the exact trimmed multiplier of each connected and disconnected term. Trimming controls the entire table, including placements at which no physical reading is requested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Hulled)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} {F : Frame κ}
variable (F : Frame κ) (o : F.Tables)

abbrev Site := Frame.Place 1 × ℕ

def basis (b : Fin F.ends.count) : Bool → F.Quantity o Site
  | true => F.read o (fun p => Flow.join p.1.1 (F.limb b p))
      (Flow.measurable_join.comp ((measurable_fst.comp measurable_fst).prodMk (F.measurable_limb b)))
  | false => (F.read o (fun p => p.1.1) (measurable_fst.comp measurable_fst)).mul
      (F.read o (F.limb b) (F.measurable_limb b))

def outer (F : Frame κ) := (F.placed 1).pull (Prod.fst : Site → Frame.Place 1) measurable_fst

def sign (F : Frame κ) (d : Bool) (p : Site) :=
  if d then F.swell p.2 else -F.swell p.2

theorem measurable_sign (F : Frame κ) (d : Bool) : Measurable (sign F d) := by
  cases d
  · exact F.measurable_swell.neg
  exact F.measurable_swell

def raw (b : Fin F.ends.count) (d : Bool) : Site → ℝ :=
  Flow.Weight.trim (basis F o b d).weight (outer F) (sign F d) F.bound

def measure (α : Wide) (b : Fin F.ends.count) (d : Bool) (p : Site) :=
  raw F o b d p * ((basis F o b d).weight.level α p / (outer F).level α p)

theorem measurable_measure (α : Wide) (b : Fin F.ends.count) (d : Bool) :
    Measurable (measure F o α b d) := by
  have ht : Measurable (fun p : Site => (α,p)) := measurable_const.prodMk measurable_id
  exact (Flow.Weight.measurable_trim _ _ (measurable_sign F d) _).mul
    (((basis F o b d).weight.measurable_level.comp ht).div ((outer F).measurable_level.comp ht))

theorem measure_bound (α : Wide) (b : Fin F.ends.count) (d : Bool) (p : Site) :
    |measure F o α b d p| ≤ F.bound :=
  Flow.Weight.trim_level _ _ _ F.bound_nonneg α p

theorem measure_cancel (α : Wide) (b : Fin F.ends.count) (d : Bool) (p : Site) :
    measure F o α b d p * ((basis F o b d).weight.level α p)⁻¹ =
      raw F o b d p * ((outer F).level α p)⁻¹ := by
  rw [measure,div_eq_mul_inv,mul_assoc,mul_right_comm _ _ (((basis F o b d).weight.level α p)⁻¹),
    mul_inv_cancel₀ (Flow.Weight.level_pos _ _ _).ne',one_mul]

theorem raw_pair (W : Flow.Family → ℝ) (b : Fin F.ends.count) (d : Bool) (p : Site) :
    raw F o b d p * (basis F o b d).form W p = (F.grown (o := o) b d).form W p := by
  cases d <;> rfl

theorem raw_paid (q : Hulled) (hq : Flow.Room.Terminal F F.bound q)
    (m : ℕ) (b : Fin F.ends.count) (d : Bool) :
    raw F o b d (Flow.Room.tag q,m) = sign F d (Flow.Room.tag q,m) := by
  apply Flow.Weight.trim_eq
  cases d
  · exact hq.product b m
  exact hq.add b m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
