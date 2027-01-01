module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Installed

/-! A single choice of correction works for the finite rows and
their symmetric limits. In particular, the actual finite changes do
not require a symmetry assumption on their boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Network Network.Flow Filter
open Slot (Mass Room)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Activity (size)
open UniqueCFT.Report (Law)
open Gap.Ready (Solution)
open Symmetry.Cube (Selected action)
open Carrier
open Meet.Terminal (rule)
open scoped Topology

variable {κ A : Type} [Fintype A] {F : Frame κ} {u γ t C J H δ : ℝ} {η : Wide}
    {m M : ℕ} {β : Group3 →* Equiv.Perm A}
    {b : Gap.Physical.Block F m u t} {h : Room F u η γ} {o : F.Tables}
    {U : A → Mass F u} {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {z : Solution b h o U hc J C} {p : Law A}

def install (hs : Selected β z) (a : Experiment.Capacity hc J δ H)
    (hr : Spin.Central m (Gap.Local.border m t) (rule hc)) (hk : Tier.Respects β K)
    (hp : ∀ g i, p.mass (β g i) = p.mass i)
    (d : ℕ → ℕ → Site → Children A (Mass F u) m)
    (v : ℕ → Children A (Mass F u) m)
    (hd : ∀ j i y x, size (d j i y x) ≤ δ)
    (hv : ∀ i x, size (v i x) ≤ δ * (((width m:ℝ)^M)⁻¹)^i)
    (hf : ∀ i, Symmetry.Fixed β action (v i))
    (hw : ∀ i y x (L : (A → Mass F u) →L[ℝ] ℝ),
      Tendsto (fun j => L (d j i y x)) atTop (𝓝 (L (v i x)))) :
    Experiment.Installed a z.edit p β M (atTop : Filter ℕ) where
  bound := z.fee
  support := hr
  old := hk
  finite := d
  limit := v
  small := hd
  decay := hv
  symmetric i := hs.correction _ _ (fun g => by rw [Symmetry.move_based β action p _ hp,hf i g])
  weak := hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
