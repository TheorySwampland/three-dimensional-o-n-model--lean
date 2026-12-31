module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Correct

/-! Apply the same activity profile to the real positive channel
and the allowance for each cell. The channel tolerance can be
chosen uniformly over the parameter ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast

open Reference Carrier Calibration
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)

variable {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m r M : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {hc : Meet.Mixing.Interior K} {δ : ℝ} {D : ℕ → ℝ}
    {R : Adjustment A E m r} {p : Law A}

omit [NormedSpace ℝ E] in
theorem Priced.single (h : Priced D (width m) M δ)
    {d : ℕ → Children A E m} (hd : ∀ i x, Activity.size (d i x) ≤ D i) (i : ℕ) (x : ↥(box m)) :
    Activity.size (d i x) ≤ δ * (((width m:ℝ)^M)⁻¹)^i := (hd i x).trans (h i)

def Priced.plan (h : Priced D (width m) M δ) (hδ : 0 ≤ δ) (hs : R.Safe hc δ)
    (ho : Tier.Respects β K) (hk : Spin.Central m r (rule hc))
    (d : ℕ → Children A E m) (he : ∀ i, Equivariant β (R.change p (d i)))
    (hd : ∀ i x, Activity.size (d i x) ≤ D i) :
    Plan β hc r M (R.fee * δ) :=
  Adjustment.correct hs hδ le_rfl ho hk d he (h.single hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast
end
