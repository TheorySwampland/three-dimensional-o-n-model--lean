module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RemoteRead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Vector

/-! Read the actual compression at the base, using the color identity on remote words and the common signed covariance of the input letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Flow.Slot (Local Mass Room point scale)
open Selection.Letter.Period.Magnetic
open Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Selection.Letter.Period.Magnetic.Initial.Window (shrink shrink_tested shrink_point reduced)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Calibration.Symmetry.Cube (push push_point turn item probe Same Cover)
open Selection.Network.Flow.Mark.Orbit (polarity)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η θ : Wide} {o : F.Tables}
    (h : Room F u η γ) (n : ℕ) (g : Group3)

open Acceleration.Menu (Signal)
open Report (Step colors colors_apply)
variable {A Θ : Type} [Fintype A] [Fintype Θ] {Δ σ : ℝ}
    {ρ : Group3 →* Equiv.Perm A} {m : ℕ}
    {s : Signal A F u Δ σ} {U : A → Mass F u}
    (ha : Natural s ρ) {h}
    (hf : ∀ g a, Same h o (Cube.action g (U (ρ g a))) (U a))

include ha hf

theorem raw_turn : ColorRead h o (colors s.mark U) := by
  intro k i O ho
  rw [colors_apply,colors_apply,map_sum,map_sum,Finset.smul_sum,map_sum]
  refine Fintype.sum_equiv (ρ k) _ _ fun a => ?_
  have he := hf k⁻¹ (ρ k a)
  rw [Cube.action,inv_inv,map_inv,Equiv.Perm.inv_def,Equiv.symm_apply_apply] at he
  have ht := ha k i (ρ k a)
  rw [Equiv.symm_apply_apply] at ht
  rw [map_smul,map_smul,he O (Cube.Cover.of_remote ho h.upper),ht,mul_smul,map_smul,map_smul]

theorem compressed_turn (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hp : Cube.Preserves F (Flow.value F.cost F.period_pos o η.width))
    (S : Step F u Δ σ m A Θ) (hop : S.op = s.R) (hm : S.mark = s.mark)
    (hx : Calibration.Gap.Release.Colors h o S s.R.base U)
    {k : ℕ} (hk : k ≠ 0) (j : ℕ) :
    ColorRead h o (Calibration.Gap.Local.vector s j n k (s.R.base,U)) := by
  have hy := (raw_turn ha hf).contract k hi
  refine (((hy.scale (s.factor 0 k)).scale (Signal.units F j n Δ))).exchange hp ?_
  intro i O ho
  rw [Calibration.Gap.Local.combined _ _ _ _ S hop hm]
  have he := hx k hk i O ho
  rw [hm] at he
  simp only [map_smul]
  exact congrArg (_ • ·) (congrArg (_ • ·) he.symm)

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
