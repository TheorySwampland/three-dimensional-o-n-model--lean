module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Height
import Mathlib.Tactic.Ring

/-! Keep the two normalized diagrams separate until they have been multiplied. After cancellation their common denominator is the weight of the placed diagram. -/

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
variable (o : F.Tables) (α : Wide)
variable {J : Type} [CommRing J] (C : ℝ →+* J) (Y : Flow.Family → J)

def read (F : Frame κ) (α : Wide) (C : ℝ →+* J) (Y : Flow.Family → J) (z : Flow.Family) :=
  C ((Flow.load F.ratio.val F.cost α.val z)⁻¹) * Y z

def plain (b : Fin F.ends.count) (d : Bool) (p : Face ι) :=
  if d then Y (attached F b p) else Y p.2.2.1.1 * Y (inside F b p)

def separated (b : Fin F.ends.count) (d : Bool) (p : Face ι) :=
  if d then read F α C Y (attached F b p)
  else read F α C Y p.2.2.1.1 * read F α C Y (inside F b p)

def term (b : Fin F.ends.count) (d : Bool) (p : Face ι) :=
  C (measure F o α b d (place p)) * separated α C Y b d p

theorem separated_eq (b : Fin F.ends.count) (d : Bool) (p : Face ι) :
    separated α C Y b d p = C (((basis F o b d).weight.level α (place p))⁻¹) * plain Y b d p := by
  cases d
  · have hl : (basis F o b false).weight.level α (place p) =
        Flow.load F.ratio.val F.cost α.val p.2.2.1.1 *
        Flow.load F.ratio.val F.cost α.val (inside F b p) :=
      Flow.Weight.mul_level ((F.read o (fun r : Site => r.1.1)
        (measurable_fst.comp measurable_fst)).weight)
        ((F.read o (F.limb b) (F.measurable_limb b)).weight) _ _
    rw [hl,mul_inv,map_mul]
    exact mul_mul_mul_comm _ _ _ _
  rfl

theorem term_eq (b : Fin F.ends.count) (d : Bool) (p : Face ι) :
    term o α C Y b d p =
      C (raw F o b d (place p)) * C (((outer F).level α (place p))⁻¹) * plain Y b d p := by
  rw [term,separated_eq o,← mul_assoc,← map_mul,measure_cancel,map_mul]

theorem static_term (Y : Flow.Family → ℝ) (b : Fin F.ends.count) (d : Bool) (p : Face ι) :
    term o α (RingHom.id ℝ) Y b d p * (outer F).level α (place p) =
      (F.grown (o := o) b d).form Y (place p) := by
  rw [term_eq,← raw_pair]
  simp only [RingHom.id_apply]
  rw [mul_right_comm,mul_assoc _ _ ((outer F).level α (place p)),
    inv_mul_cancel₀ (Flow.Weight.level_pos _ _ _).ne',mul_one]
  cases d <;> rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
