module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Principal

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)
open Letter.Period.Magnetic
variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η : Wide} (X : Supply κ Q Δ p d u η)
    (hd : 3 ≤ d) (h : Gap σ Q Δ d) (ht : Δ+2*σ ≤ 3)

local notation "E" => Mass X.F u
local notation "B" => X.F.ratio.val
local notation "L" => X.lower ht
variable (s : Spectrum Q Δ) (k : ℕ)
open Initial.Window (shrink)
open Mark.Orbit (project idempotent)
open Filter
open scoped Topology

theorem substitute
    (hr : Initial.Normal.Replaces (L) X.c (X.plain hd) k) :
    Initial.Place.Substitute X.h X.o (X.replacement h s k) := by
  intro O hO I hI c n
  let R := X.replacement h s k
  let Y := fun m i => cutoff (X.one_le hd) m (I i)
  let Z := fun m i => X.T hd (project (Y m) i)
  have hz : Tendsto Z atTop (𝓝 I) := by
    have hy : Tendsto (fun m i => X.T hd (Y m i)) atTop (𝓝 I) :=
      tendsto_pi_nhds.mpr fun i => tilt_limit (X.one_le hd) (I i)
    have ht' := (project.continuous.tendsto I).comp hy
    rw [hI] at ht'
    exact ht'.congr (fun m => project_tilt (X.one_le hd) η (Y m))
  have he (m : ℕ) : X.see O (shrink X.h n (Z m c)) =
      X.see O (Initial.projected R (Z m) c n) := by
    have ha : shrink X.h n (Z m c) = X.T hd (shrink (L) n (project (Y m) c)) :=
      shrink_tilt (X.one_le hd) X.h (L) n _
    have hb : Initial.projected R (Z m) c n =
        X.T hd ((L).replacement X.c (X.plain hd) k n c (X.ground hd) (project (Y m))) :=
      X.projected_tilt hd h ht s k _ c n
    rw [ha,hb,X.paired,X.paired]
    exact congrArg (_ * ·) (hr O hO _ (idempotent _) c n)
  have hi := (tendsto_pi_nhds.mp hz c)
  have hf := ((R.first R.base).continuous.tendsto I).comp hz
  have hg := ((R.main n c R.base).continuous.tendsto _).comp hf
  have hh := ((R.residual n R.base).continuous.tendsto _).comp hi
  have hp : Tendsto (fun m => Initial.projected R (Z m) c n) atTop
      (𝓝 (Initial.projected R I c n)) := hg.add hh
  have hu := ((shrink X.h n).continuous.tendsto _).comp hi
  exact tendsto_nhds_unique (((X.see O).continuous.tendsto _).comp hu |>.congr
    he) (((X.see O).continuous.tendsto _).comp hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
