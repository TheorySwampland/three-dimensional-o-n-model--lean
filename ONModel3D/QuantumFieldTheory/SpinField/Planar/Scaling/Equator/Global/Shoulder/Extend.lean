module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Extend.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Extend.Limit

/-! Horizontal extension and exhaustion for the same shoulder test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm Arm.Slot.Step.Jump

theorem extend {S : Finset Sweep.Site → ℝ} {α K τ w L p : ℝ} {m : Form}
    {c : ℂ} {f : ℝ → ℝ} {A X : Set ℂ}
    (hs : Submodular S) (he : ExteriorMonotone S) (ht : TranslationInvariant S)
    (hα : 0 < α) (hg : Rim.Rate.Power (Rim.G S) (1/8) α)
    (hK : 0 ≤ K) (hτ : τ ∈ Ioc (0:ℝ) (1/32)) (hp : p ∈ Ioc (0:ℝ) (1/8))
    (h : Frame m K τ c w L f) (ha : Cut f A) (hx : Test τ p c w L f X) :
    ∃ (g : ℝ → ℝ) (B : Set ℂ), Cut g B ∧ (∀ x, |g x - c.im| ≤ L) ∧
      fee S (box c w (2*L)) X A = fee S (box c w (2*L)) X B ∧
      (∀ n : ℕ, Frame m K τ c (w * 2^n) (L * 2^n) g ∧
        Test τ (p / 2^n) c (w * 2^n) (L * 2^n) g X) ∧
      Tendsto (fun n : ℕ => fee S (box c (w * 2^n) (2 * (L * 2^n))) X B)
        atTop (𝓝 0) := by
  obtain ⟨g,B,hb,hh,hl,heq,hg'⟩ := Extend.data S hK hτ.1 h ha hx
  exact ⟨g,B,hb,hh,heq,hg',Extend.limit hs he ht hα hg hτ.1 hp.2 h hx hb hh hl⟩
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder
end
