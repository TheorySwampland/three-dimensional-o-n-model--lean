module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Cost.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Value
import Mathlib.Tactic.Linarith

/-! Cancel the auxiliary middle reading before identifying the two selected endpoint values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost

open Set Metric Real Biarc
open Latitude (belt widths)
open Refined.Cell (envelope Seam)
open Loop (patch)
open Loop.Ratio (radius)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Ledger (Bank balance amount)
open scoped Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x Ω : H} {ξ : ℝ → H}
    {n : ℕ} {A h L l a b s C R θ κ u v t T D B γ q q' : ℝ} {p z y : ℂ} {f k : Frame}
    {F E U V W : Set ℂ} {e : Bool} {j : ℝ × ℝ}

local notation "𝓜" => planeNet G.net

open Filter MeasureTheory
open scoped Topology
variable {D₁ D₂ t₁ t₂ K₁ K₂ r : ℝ}

variable [TopologicalSpace.SeparableSpace H]
    {τ : ℝ × ℝ → ℝ} {Y Z : ℝ × ℝ → Set ℂ} {I : ℝ → Set ℂ}

theorem listed (hm : Witness.TableReady G x) (hs : Cap.Select.Selected G x τ)
    (hy : Bow.Listed τ Y) (hj : j ∈ patch) (hh : 0 < h)
    (hr : Rim n C h (Y j)) (he : Y j ⊆ Physical.hull (radius j)) :
    value G x j (Y j) = Slice.entropy G x τ j (Y j) := by
  have hc := hr.covers hh
  have hw : Cap.Window (radius j) (Y j) :=
    ⟨hr.opened,he.trans (subset_closure.trans (Cell.hull_inside (ratio_mem hj))),hc⟩
  rw [value,(hm.2 j hj).eq hw (hs.1 j hj).1 (hy j hj hc)]
  rfl

theorem pair (hm : Witness.TableReady G x) (hs : Cap.Select.Selected G x τ)
    (hy : Bow.Listed τ Y) (hz : Bow.Listed τ Z) (ht : θ ∈ belt) (hh : 0 < h)
    (h₁ : Cut n C θ h l (fun r => Y (θ,r)) I)
    (h₂ : Cut n C θ h l I (fun r => Z (θ,r)))
    (hg : Cover (fun r => value G x (θ,r) (I r) - value G x (θ,r) (Y (θ,r))) B)
    (hf : Cover (fun r => value G x (θ,r) (Z (θ,r)) - value G x (θ,r) (I r)) B)
    (hB : B ≤ A) :
    Cover (fun r => Slice.entropy G x τ (θ,r) (Z (θ,r)) -
      Slice.entropy G x τ (θ,r) (Y (θ,r))) (2*A) := by
  obtain ⟨g,hg,hg',hg₀⟩ := hg
  obtain ⟨f,hf,hf',hf₀⟩ := hf
  refine ⟨fun r => f r + g r,hf.add hg,?_,?_⟩
  · rw [integral_add hf hg]
    linarith only [hg',hf',hB]
  filter_upwards [hf₀,hg₀,ae_restrict_mem (show MeasurableSet widths from measurableSet_Ioo)]
    with r hr hr' hw
  have hj : (θ,r) ∈ patch := ⟨ht,hw⟩
  have ha := h₁.motion.inside r hw
  have hb := h₂.motion.inside r hw
  rw [← listed hm hs hz hj hh (h₂.motion.shape r hw).2 hb.2,
    ← listed hm hs hy hj hh (h₁.motion.shape r hw).1 (ha.1.trans ha.2)]
  exact (abs_sub_le _ (value G x (θ,r) (I r)) _).trans (add_le_add hr hr')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Cost
end
