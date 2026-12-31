module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative.Interior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Probe.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Average

/-! A trial bound on the actual, unaveraged interaction yields the canonical derivative of the orbit vector after the finite group average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative

open Finset Filter MeasureTheory Reference Carrier
open Meet.Reading (Hilbert project positive)
open Meet.Restart
open Meet.Restart.Layer (translate difference difference_bound)
open Meet.Taylor (table loss loss_nonneg)
open Recovery.Letter (Word)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {κ d D c C B ε : ℝ} {n R k : ℕ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (Slim Symmetric average)
open Carrier.Feedback (summed)
open Trial (Whole)

variable {β : Group3 →* Equiv.Perm A}
    {f : ∀ r, Word A r → ℝ} {V : Hilbert p} {hp : ∀ S x, 0 < entries p S x}
    {e E : ℝ}

theorem HasTrial.average [Nonempty A] (h : HasTrial p f) (hs : Symmetric β p) :
    HasTrial p (Tier.average β f) := by
  obtain ⟨M,hM,H,L,K,hK,k,c,hc,hw⟩ := h
  refine ⟨M,hM,max M H,L,K,hK,k,c,hc,fun s hs' R hR => ?_⟩
  exact Passage.large_average hs (hw s hs' R ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hR))
    hM ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hR)

theorem HasTrial.identifies [Nonempty A] (h : HasTrial p f) (hh : Homogeneous p)
    (hκ : 0 < κ) (hl : Lower p κ) (ha : Passage.Annular p c C) (hc : 0 < c)
    (hd : 0 < d) (hf : Decays p 2 d D f) (he : 0 < e) (hv : Slim hp 2 e E V)
    (heq : summed p f = V) : Identifies p (Carrier.gradient hh (canon hp V) 0) := by
  obtain ⟨_,_,_,_,_,_,_,_,hr,hw⟩ := h
  have hu := hw.potential hr hl hκ hh hf hd ha hc 0
  have hv' := hv.decays (by decide) he
  have ha' : HasSum (fun u => difference p 0 (translate hh u V)) (Carrier.gradient hh f 0) := by
    rw [← heq,← Probe.root_gradient hh hd hf]
    exact Probe.root_series hh hd hf
  rw [(canon_gradient hp V hh (half_pos he) le_rfl hv' 0).unique ha']
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Derivative
end
