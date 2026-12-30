module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Center
import Mathlib.Tactic.Ring

/-! A symmetric input can be centered at a cost of two in the layer
budget. In particular the initial difference of the two physical
potentials is admissible modulo constants. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Feedback (summed)
open Spin (carryWord)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {k : ℕ} {d D : ℝ} {f g : ∀ r, Word A r → ℝ}
    {β : Group3 →* Equiv.Perm A}

theorem zero_decays (h : 1 ≤ k) : Decays p k d 0 0 := by
  have hz : ∀ i ∈ (∅ : Finset Unit), Decays p k d ((fun _ : Unit => (0:ℝ)) i)
      ((fun _ : Unit => (0 : ∀ r, Word A r → ℝ)) i) := by simp
  simpa only [sum_empty] using Decays.sum hz h

theorem constant_shifts (hh : Homogeneous p) (hk : 1 ≤ k) (c : ℝ) :
    Couple.Shifts hh k d 0 (c • (Hilbert.tests p).one) := by
  have hz : summed p 0 = 0 := by simpa only [zero_smul] using (summed_scale (p := p) 0 0)
  refine ⟨c,fun _ => 0,fun _ => zero_decays hk,?_⟩
  simp only [hz,map_zero,sub_self,sum_const_zero,add_zero]

theorem center_input (hh : Homogeneous p) (hk : 1 ≤ k) (hd : 0 < d)
    (hf : Decays p (2*k) d D f) (hβ : ∀ r a y, f r (carryWord β a r y) = f r y) :
    Spin.Admissible β p (2*k) d (D+D) (zeroMean p f) ∧
      Couple.Shifts hh (2*k) d 0 (summed p f - summed p (zeroMean p f)) := by
  refine ⟨⟨zeroMean_decays (by omega) hf,fun r a y => ?_,zeroMean_mean _ _⟩,?_⟩
  · rw [zeroMean,hβ,zeroMean]
  obtain ⟨c,hc⟩ := zeroMean_sum hd hk hf
  rw [hc]
  exact constant_shifts hh (by omega) c

/-- Symmetrization followed by centering supplies an admissible input. -/
theorem average_input (h : Symmetric β p) (hh : Homogeneous p) (hp : ∀ V x, 0 < entries p V x)
    (hk : 1 ≤ k) (hd : 0 < d) (hf : Decays p (2*k) d D f) :
    Spin.Admissible β p (2*k) d (D+D) (zeroMean p (average β f)) ∧
      Couple.Shifts hh (2*k) d 0 (summed p (average β f) - summed p (zeroMean p (average β f))) :=
  center_input hh hk hd (h.average_decays hp (by omega) hf) (average_carry β f)

/-- Initial input for two reports with a common alphabet and action. -/
theorem initial (h : Symmetric β p) (h' : Symmetric β q) (hh : Homogeneous q)
    (hp : ∀ V x, 0 < entries p V x) (hq : ∀ V x, 0 < entries q V x)
    (hk : 1 ≤ k) (hd : 0 < d) (hf : Decays p (2*k) d D f) (hg : Decays q (2*k) d D g) :
    let v := Relative.variation p q (average β f) (average β g)
    Spin.Admissible β q (2*k) d (6*D) (zeroMean q v) ∧
      Couple.Shifts hh (2*k) d 0 (summed q v - summed q (zeroMean q v)) := by
  intro v
  have he : v = average β (Relative.variation p q f g) := variation_average h h' f g
  rw [he,show 6*D = 2*D+D+(2*D+D) by ring]
  exact average_input h' hh hq hk hd (variation_decays hp hq (by omega) hf hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
