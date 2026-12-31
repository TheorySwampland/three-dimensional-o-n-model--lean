module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward.Tail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The forward comparison between the two chosen potential representatives, with the full centered coefficient at each retained order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward

open Finset MeasureTheory Reference NonGaussian
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert positive)
open Chain.Scale.Report (distance)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (Route average Respects)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent)
open Actual.Update.Ring (Step Physical)
open Real (exp log)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η ε κ : ℝ} {A : Type}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A}

set_option maxHeartbeats 600000 in
theorem physical (h₀ : Physical ν η) (h₁ : ForwardExpansion ν ε)
    (hc : Meet.Mixing.Interior K) (r : Route A (Word A m))
    (hr : r.kernel = Meet.Terminal.rule hc 0) (β : Group3 →* Equiv.Perm A)
    (hK : Respects β K) (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (j M : ℕ) (_hj : 1 ≤ j) (hM : 1 ≤ M) :
    Result ν (min η ε) hc r β hκ j M := by
  obtain ⟨I,J,hI,hJ,hf⟩ := h₁ hc r hr β hK κ hκ hκ' (Clip.length j) (2*M)
    (by unfold Clip.length; omega) (by omega)
  refine ⟨I,J,hI,hJ,?_⟩
  intro d hd D hD e he b hb u a
  obtain ⟨c,hc₀,C,hC,ht⟩ := simultaneous h₀ m (Clip.length j) M hM he
  obtain ⟨T,hT,σ,hσ,v,ξ,hξ,hw⟩ :=
    hf d hd D hD e he b hb u a (((j+1:ℕ):ℝ)/c) (by positivity)
  refine ⟨min σ b,lt_min hσ hb,v+u+1,min ξ (min (1/3) (1/(1+C))),by positivity,?_⟩
  intro μ p p' q q' f f' g g' H H' hp hq L P O δ hδ hP hO ho hv y hy hy' hdis hinv hH hZ hZ'
  obtain ⟨hδ₀,hδ₁⟩ := le_min_iff.mp hδ
  obtain ⟨hξ',hy₀⟩ := le_min_iff.mp hy'
  obtain ⟨hy₁,hy₂⟩ := le_min_iff.mp hy₀
  have hy₃ : y ≤ 1 := by linarith only [hy₁]
  have hs : Step ν hc q q' η :=
    ⟨hq.base.homogeneous,hq.push,L,P,O,κ,δ,hδ₀,hP,hO,ho⟩
  obtain ⟨c₀,hc₁⟩ := ht hc (positive hq.base.lower hκ) (positive hq.top.lower hκ) hs
    (hH.mono (le_max_right _ _) le_rfl hy₃)
  have hf' := hw μ p p' q q' f f' g g' H hp hq P O hδ₁ hP hO ho hv y hy hξ' hdis
    hinv (hH.mono (le_max_left _ _) le_rfl le_rfl) hZ
  let N := ⌈T*(1-log y)⌉₊
  have hh := replace_output (by omega : 2 ≤ 2*M) hb hf'
    (hZ'.mono (le_max_right _ _) le_rfl le_rfl) (hc₁ N)
  exact hh.mono le_rfl (shift_price hy hy₁ v u)
    (price hc₀ hC hy hy₃ hy₂ hT (Nat.le_ceil _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward
end
