module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Decay.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Read.Coordinates
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Decay

/-! For every physical cutoff at least three, the real reverse orbit
rescaled at that cutoff is absolutely summable on the kernel of its
entire set of physical coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Reference Critical Meet.Reading Meet.Reading.Orbit
open Letter.Packet Letter.Packet.Field
open LocalTest (regular)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

theorem decays_at {T d α : ℝ} (hd : d < α) (hα : 0 ≤ α)
    (hcut : cut Q Δ α = cut Q Δ T) :
    Decays (atEnergy d v) (LinearMap.ker (readings v T)) := by
  refine decays_of_band v (readings v T) hd hα (fun hx hz => ?_)
  rw [hcut]
  exact readings_high v T hx hz

theorem decays {T : ℝ} (hT : 3 ≤ T) :
    Decays (atEnergy T v) (LinearMap.ker (readings v T)) := by
  obtain ⟨α,ha,hcut⟩ := Digit.Hole.cutoff_gap v.system T
  exact decays_at v ha.1 ((by norm_num : (0:ℝ) ≤ 3).trans (hT.trans ha.1.le)) hcut

theorem absolute {T : ℝ} (hT : 3 ≤ T) (x : regular v.fixed) (hx : readings v T x = 0) :
    Absolute (fun t : ℕ => ((atEnergy T v)^t) x) := by
  have he : invisible (LinearMap.id : Module.End ℝ (regular v.fixed)) (readings v T) =
      LinearMap.ker (readings v T) := by
    ext y
    simp [invisible,LinearMap.mem_ker]
  have hd : Decays (atEnergy T v)
      (invisible (LinearMap.id : Module.End ℝ (regular v.fixed)) (readings v T)) := by
    rw [he]
    exact decays v hT
  exact hd.absolute (atEnergy_spatialTail v T) (atEnergy_extends v T) id_retraction
    (readings_controlled v T) (fun _ => rfl) ⟨rfl,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
