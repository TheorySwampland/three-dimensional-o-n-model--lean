module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Partition.Uniform

/-! The finite rectangle charges and eight-arm estimate supply every shifted opening test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion


variable {S : Finset Sweep.Site → ℝ} {M β : ℝ}

open Inner Window.Pulse Potential

variable {B C d z : ℝ} {b : ℕ → ℝ} {U : ℕ → Finset Sweep.Site}
  {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}

theorem compact (h : Tube.Box S U R) (hs : StripEntropy S M)
    (hf : FlipInvariant S) (he : ExteriorDecay S) (hc : 0 ≤ C)
    (hw : ∀ᵐ ω ∂Sweep.law, Tube.Box.Bound U R ω C d)
    (ha : ∃ A, 0 ≤ A ∧ ∀ r > 0, excess S r (8*r) ≤ A) : CompactShell S := by
  obtain ⟨A,_,ha⟩ := ha
  exact (doubling h hs he hf hc hw (le_max_left (1:ℝ) A)
    (fun r hr => (ha r hr).trans (le_max_right ..))).compact hs

theorem Total.shoulder (hs : StripEntropy S M) (hf : FlipInvariant S) (he : ExteriorDecay S)
    (hc : BufferedExterior S C d) (hsum : Total S z) (hb : Potential.Aperture (opening z) B) :
    Shoulder S (freeSlope S) (opening z) (fun j => debit S (opening z j)) := by
  refine ⟨fun _ => debit_nonneg hs hf he _,fun _ => debit_integrable hs _,?_,
    comparison hs hf he hc hb⟩
  intro k
  obtain ⟨D,hD,h⟩ := hsum k
  exact ⟨D,hD,h z ⟨sub_le_self z (by norm_num),le_rfl⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side
end
