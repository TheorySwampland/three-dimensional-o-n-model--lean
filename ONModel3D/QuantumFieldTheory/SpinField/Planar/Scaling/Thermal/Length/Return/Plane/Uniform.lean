module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Kernel

/-! The plane comparison reads the repeated point on the opposite
side at the same stage of the main temperature sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Collision QFTInfra.Foundation
open Collision.Ring (Wall)
open Cloud (Close ne_mirror_of_neg)
open FirstZero.Return (Tail)
open FirstZero.Orbit (reading)

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge}
    {U : Tail}

theorem reflected_close_at (h : SampleAt ν S z μ Γ U)
    (k : ℕ) {w : Wall} {x : Point 2} (hx : w.gap x < 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : List (Point 2), P.Nodup → Q.Nodup →
      Close δ P (List.replicate k x) → Close δ Q (List.replicate k x) →
      |reflected U ν z w P Q - reading μ k x (w.mirror x)| ≤ ε := by
  obtain ⟨ρ,hρ,he⟩ := readout_collision_on h.toSnapshot k (ne_mirror_of_neg hx) ε hε
  refine ⟨min ρ (-w.gap x), lt_min hρ (neg_pos.mpr hx), ?_⟩
  intro P Q hi hj hp hq
  have hd : min ρ (-w.gap x) ≤ -w.gap x := min_le_right _ _
  have hn := (hp.interior hd).mirror_nodup (hq.interior hd) hi hj
  refine he Q (P.map w.mirror) hn (hq.mono (min_le_left _ _)) ?_
  simpa only [List.map_replicate] using (hp.mono (min_le_left _ _)).mirror w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
