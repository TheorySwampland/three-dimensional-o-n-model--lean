module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine.Plane

/-! One installed correction uses exactly the normalized singleton
input at every finite site and its symmetric limiting graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine

open Network Network.Flow Filter Finset
open Slot (Mass Room)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Activity (size)
open UniqueCFT.Report (Law)
open Gap.Broad (Solution)
open Gap.Broad.Exchange (Selected)
open Symmetry.Cube (action)
open Carrier
open Meet.Terminal (rule)
open scoped Topology

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r γ t C J H δ ε : ℝ} {η : Wide}
    {m M : ℕ} {β : Group3 →* Equiv.Perm A}
    {b : Gap.Broad.Buffer F m u (Length.width F δ) t} {h : Room F u η γ} {o : F.Tables}
    {U : A → Mass F u} {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {z : Solution b h o U hc J C} {p : Law A} (l : Length F u r δ)

def install (hs : Selected β z) (a : Experiment.Capacity hc J ε H)
    (hr : Spin.Central m (Gap.Local.border m t) (rule hc)) (hk : Tier.Respects β K)
    (hp : ∀ g i, p.mass (β g i) = p.mass i)
    (d : ℕ → ℕ → Entries A F (r*(1/2+δ)) r)
    (v : ℕ → Entries A F (r*(1/2+δ)) r)
    (hd : ∀ j i y x, size (inputs l h m (d j i) y x) ≤ ε)
    (hv : ∀ i, size (normalize l h ∘ cell (v i) 0) ≤ ε * (((width m:ℝ)^M)⁻¹)^i)
    (hf : ∀ i, Uniform β η (v i))
    (hw : ∀ i, Tendsto (fun j => d j i) atTop (𝓝 (v i))) :
    Experiment.Installed a z.edit p β M (atTop : Filter ℕ) where
  bound := z.fee
  support := hr
  old := hk
  finite j i y := inputs l h m (d j i) y
  limit i _ := normalize l h ∘ cell (v i) 0
  small := hd
  decay i _ := hv i
  symmetric i := hs.correction _ _ (fun g => by
    rw [Symmetry.move_based β action p _ hp]
    refine congrArg (Symmetry.based p) ?_
    funext x c
    exact normalized l h g ((hf i).strong 0 g c))
  weak i y x L := by
    have ht (c : A) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hw i) {address y x}) (fun _ => c)
    refine L.continuous.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun c => ?_)
    change Tendsto (fun j => normalize l h (cell (d j i) (address y x) c)) atTop
      (𝓝 (normalize l h (cell (v i) 0 c)))
    rw [(hf i).flat l h 0 (address y x)]
    exact (normalize l h).continuous.continuousAt.tendsto.comp
      ((Acceleration.Bundle.home (address y x)).continuous.continuousAt.tendsto.comp (ht c))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Affine
end
