module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Install

/-! One installed correction uses exactly the normalized singleton
input at every finite site and its symmetric limiting graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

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

def choice (hs : Selected β z) (a : Experiment.Capacity hc J ε H)
    (hr : Spin.Central m (Gap.Local.border m t) (rule hc)) (hk : Tier.Respects β K)
    (hp : ∀ g i, p.mass (β g i) = p.mass i)
    (d : ℕ → ℕ → Entries A F (r*(1/2+δ)) r)
    (v : ℕ → A → Mass F (r*(1/2+δ)))
    (hd : ∀ j i y x, size (inputs l h m (d j i) y x) ≤ ε)
    (hv : ∀ i, size (normalize l h ∘ v i) ≤ ε * (((width m:ℝ)^M)⁻¹)^i)
    (hf : ∀ i, Symmetry.Spatial.Strong β η (v i))
    (hw : ∀ i y c (L : Mass F (r*(1/2+δ)) →L[ℝ] ℝ),
      Tendsto (fun j => L (cell (d j i) y c)) atTop (𝓝 (L (v i c)))) :
    Experiment.Installed a z.edit p β M (atTop : Filter ℕ) where
  bound := z.fee
  support := hr
  old := hk
  finite j i y := inputs l h m (d j i) y
  limit i _ := normalize l h ∘ v i
  small := hd
  decay i _ := hv i
  symmetric i := hs.correction _ _ (fun g => by
    rw [Symmetry.move_based β action p _ hp]
    refine congrArg (Symmetry.based p) ?_
    funext x c
    exact normalized l h g (hf i g c))
  weak i y x L := by
    classical
    have he (W : A → Mass F u) : L W =
        ∑ c, L (Pi.single c (W c)) := by
      rw [← map_sum,Finset.univ_sum_single]
    have eq (j : ℕ) := he (inputs l h m (d j i) y x)
    rw [funext eq, he (normalize l h ∘ v i)]
    exact tendsto_finsetSum _ fun c _ => hw i (address y x) c
      (L.comp ((ContinuousLinearMap.single ℝ (fun _ : A => Mass F u) c).comp (normalize l h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
