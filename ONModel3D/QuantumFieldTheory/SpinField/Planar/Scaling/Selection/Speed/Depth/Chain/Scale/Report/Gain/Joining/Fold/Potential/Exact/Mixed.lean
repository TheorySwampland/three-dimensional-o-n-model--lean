module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Secant
import Mathlib.Tactic.Abel

/-! The base field may vary by a translation difference in each full marked response, even before taking the quotient of the output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Filter Finset MeasureTheory NonGaussian Reference
open Chain.Scale.Report.Gain.Carrier (Decays summed_scale)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (zeroMean zeroMean_decays zeroMean_sum zeroMean_mean)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open Actual.Update.Ring (Step input)
open Actual.Update.Power (Form extract weightCost secantCost)
open Actual.Overlap (Stable)
open Actual.Physical (Centered)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ e b B C c t D E : ℝ} {m d k : ℕ}
    {q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H G U V : Layers A}

theorem forward_sub (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (z : Letters A) (d : ℕ) (H U V : Layers A) :
    forward hc hq z d H (U-V) = forward hc hq z d H U - forward hc hq z d H V := by
  change Update.Power.center z (increment hc hq d H (U-V)) =
    Update.Power.center z (increment hc hq d H U) - Update.Power.center z (increment hc hq d H V)
  rw [Overlap.mixed_sub,map_sub]

theorem equal_centered (hz : ∀ S x, 0 < entries z S x) (hc : 0 < c)
    (hU : Decays z 2 c C U) (hV : Decays z 2 c C V) (he : summed z U = summed z V) :
    summed z (zeroMean z U) = summed z (zeroMean z V) := by
  have h₁ := Centered.layers hz (le_refl 2) hc (zeroMean_decays (by decide) hU)
    (zeroMean_mean _ _)
  have h₂ := Centered.layers hz (le_refl 2) hc (zeroMean_decays (by decide) hV)
    (zeroMean_mean _ _)
  obtain ⟨a,ha⟩ := zeroMean_sum hc (le_refl 1) hU
  obtain ⟨b,hb⟩ := zeroMean_sum hc (le_refl 1) hV
  refine unique_center h₁ h₂ ⟨b-a,?_⟩
  rw [sub_smul,← ha,← hb,he]
  abel

variable [Nonempty A]

theorem mixed (hr : Stable ν η) (hp : Screen ν η) (hs : Step ν hc q z η)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
    (hδ : 0 < δ) (hD : 0 < D)
    (hH : Decays q (input d 2) δ D H) (hG : Decays q (input d 2) δ D G)
    (hV : Decays q (input d 2) δ D V) (hb : 0 < b)
    (h : Chain.Scale.Report.Gain.Carrier.Couple.Shifts hs.homogeneous (input d 2) b B
      (summed q H - summed q G)) :
    summed z (forward hc hq z d H V) = summed z (forward hc hq z d G V) := by
  obtain ⟨c,hc',C,_,hw⟩ := tail hp m d 2 (by decide) hδ hD
  exact equal_centered hz hc' (hw hc hq hz hs hH hV) (hw hc hq hz hs hG hV)
    (Overlap.mixed hr hp hs hq hz hδ hD hH hG hV hb h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
